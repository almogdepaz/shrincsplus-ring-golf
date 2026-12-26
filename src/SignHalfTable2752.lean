import SignHalf2752
import SignSelectedSetup

/-! The width-54 count table of the selected signer, from startup to
the scan invariant and through the history update on a paid failure. -/

namespace Alias29.U2752.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Alias29.Images.Dp (DpInMem cntW cnt_lt64)
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000
attribute [local irreducible] SaltWire.index SaltWire.hide

namespace HalfDecode

/-- The width-54 specialization of the count recurrence used in
`Uniform2752.StartCounts.cntW_eq_ways`. The induction uses the same
`row` theorem as the executable decoder. -/
private theorem count_eq (k j : Nat) : cntW 54 k j = count k j := by
  induction k generalizing j with
  | zero =>
    rw [cntW,count,Rank.ways_eq]
    by_cases h : j = 0
    · subst j
      rw [if_pos rfl]
      symm
      refine Finset.card_eq_one.mpr ⟨fun i => i.elim0,?_⟩
      ext d
      rw [Finset.mem_singleton,Rank.mem_words]
      exact ⟨fun _ => Subsingleton.elim _ _,fun _ => ⟨fun i => i.elim0,by simp⟩⟩
    · rw [if_neg h]
      symm
      apply Finset.card_eq_zero.mpr
      refine Finset.eq_empty_of_forall_notMem fun d hd => h ?_
      simpa using (Rank.mem_words.mp hd).2.symm
  | succ k ih =>
    rw [row,cntW]
    apply Finset.sum_congr rfl
    intro d _
    rw [block,ih]

theorem from_counts {s : MachineState} (ht0 : DpInMem s 0x28000 54 435) : Table s := by
  intro k hk j hj
  rw [ptr,show 0x28200+k*8192+j*8 = 0x28000+8192*k+512+8*j by omega, ht0 k hk j hj,
    bv_ofNat_toNat_of_lt (cnt_lt64 le_rfl hk _),count_eq]

/-- Exactly the doublewords read by the HT0 decoder. -/
def Cell (a : Word) := ∃ k ≤ 11, ∃ j ≤ 435, a = ptr k j

theorem Cell.bounds {a : Word} (d : Cell a) : 0x28200 ≤ a.toNat ∧ a.toNat < 0x40000 := by
  obtain ⟨k,hk,j,hj,rfl⟩ := d
  rw [ptr,bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem Cell.outside {a : Word} (d : Cell a) : Scan.Outside a := by
  have lo := d.bounds.1
  exact ⟨by rintro rfl; exact absurd lo (by decide),
    by rintro rfl; exact absurd lo (by decide), .inr (by omega)⟩

theorem Table.preserve {s t : MachineState} (tab : Table s)
    (frame : ∀ a, Cell a → t.getMem a = s.getMem a) : Table t := by
  intro k hk j hj
  rw [frame _ ⟨k,hk,j,hj,rfl⟩,tab k hk j hj]

end HalfDecode

namespace Scan

variable {entry s t : MachineState} {h : Hash} {mark : Mark}
  {n k : Nat} {st : St} {p : Place} {f : Stage}

/-- `Live.more` preserves the projected table on the skip path. -/
def withCounts (entry : MachineState) (h : Hash) : Invariant := fun fs m =>
  savedHistory entry h fs m ∧
  ∀ k (hk : k ≤ 11) j (hj : j ≤ 435),
    (m ⟨HalfDecode.ptr k j, HalfDecode.Cell.outside ⟨k,hk,j,hj,rfl⟩⟩).toNat = HalfDecode.count k j

theorem records_withCounts (entry : MachineState) (h : Hash) :
    Records (withCounts entry h) :=
  fun fs s d => records_saved entry h fs s d.1

theorem Live.ht0 (live : Live entry h mark (withCounts entry h) n k st s) :
    HalfDecode.Table s := live.tables.2

theorem Live.ht0_frame (live : Live entry h mark (withCounts entry h) n k st s)
    (f : Frame s t) : HalfDecode.Table t :=
  live.ht0.preserve (fun a ha => f.mem a ha.outside)

theorem Paying.ht0 {i : Nat} {a : BitVec 256}
    (pay : Paying s t i a p) (live : Live entry h mark (withCounts entry h) n k st s) :
    HalfDecode.Table t :=
  live.ht0.preserve (fun b hb => pay.outside b hb.outside)

private theorem Live.add_counts (live : Live entry h mark (savedHistory entry h) n k st s)
    (tab : HalfDecode.Table s) : Live entry h mark (withCounts entry h) n k st s :=
  ⟨live.fuel,live.slot,live.paid,live.length,live.tape,live.ready,live.target,live.tables,tab⟩

/-- Supply the decoder table from the actual selected path. The input
workspace is zero by the initial-state theorem used in `Chosen.run_table`. -/
theorem Chosen.execute_table {input : ShrincsGolf.Input images2752.sizes .sign}
    (d : Chosen (initialState images2752 .sign input) mark s) (h : Hash) :
    let z := initialState images2752 .sign input
    ∃ v j c, j ≤ 55507 ∧ c ≤ 55654 ∧
      Live z h mark (withCounts z h) (2^25) 26 ([],fun _ => 0) v ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + j) (s.setPC 0x1018)) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge c 1 := by
  obtain ⟨u,j,c,hj,hc,run,ht0,counted⟩ := d.run_table
  obtain ⟨v,frame,live,cost⟩ := counted.execute_high (BeforeSeed.initial input) h
  have table : HalfDecode.Table v := (HalfDecode.from_counts ht0).preserve
    (fun a ha => frame a (by have := ha.bounds; omega))
  refine ⟨v,3647+j,c+3776,by omega,by omega,
    live.add_counts table,fun fuel => ?_⟩
  rw [← Nat.add_assoc,run.execute,evalWithAnswerFn_map,cost,charge_charge]

/-- A paid visit supplies its frame up to the failure site. The two
bitmap stores, the retry branch and the resumed header need no further
table hypotheses. -/
theorem Live.failed_table (live : Live entry h mark (withCounts entry h) (n+1) (k+1) st s)
    (site : FailureAt t p f) (base : t.getReg .x2 = 0x18d0)
    (paid : (t.getMem 0x18d8).toNat + k = 26)
    (ix : 0 < k → t.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (keep : ∀ a, RetryWord a ∨ Bitmap.Region a ∨ HalfDecode.Cell a → t.getMem a = s.getMem a) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let next : St := ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    Piece image h (after entry h mark (withCounts entry h) n k (.retry next)) t 0 := by
  intro a next
  obtain ⟨saved,bitmap⟩ := saved_iff.mp live.tables.1
  have old := Bitmap.preserve (t := t) bitmap (fun b hb => keep b (.inr (.inl hb)))
  obtain ⟨j,u,r,w⟩ := site.run base old
  have paid' : (u.getMem 0x18d8).toNat + k = 26 := by
    rw [w.frame _ (by unfold Bitmap.Region; decide)]
    exact paid
  have ix' : 0 < k → u.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n) := by
    rw [w.frame _ (by unfold Bitmap.Region; decide)]
    exact ix
  have data : Saved entry h u :=
    saved.keep (fun b hb => (w.frame _ hb.away).trans (keep b (.inl hb)))
  have table : HalfDecode.Table u := by
    apply live.ht0.preserve
    intro b hb
    have := hb.bounds
    exact (w.frame b (by unfold Bitmap.Region; omega)).trans (keep b (.inr (.inr hb)))
  have join : Piece image h (after entry h mark (withCounts entry h) n k (.retry next)) u 0 := by
    apply retry_piece w.pc w.state paid' ix'
    intro _ _
    have bound := live.fuel.2
    refine ⟨by omega, ?_, ?_, data.message, data.lo, data.hi, ?_, ?_, ?_⟩
    · change ((p,f)::st.1).length + k = 26
      rw [List.length_cons]
      have := live.length
      omega
    · intro i hi
      change Function.update st.2 (Refresh.pos (2^25) n) a i = _
      by_cases same : i = Refresh.pos (2^25) n
      · rw [same,Function.update_self]
        rfl
      · rw [Function.update_of_ne same]
        have ne : i.val ≠ 2^25 - (n+1) := fun e => same (Fin.ext e)
        exact live.tape i (by omega)
    · intro i hi
      refine Eq.trans ?_ (live.target.table i hi)
      unfold MachineState.getWord32
      rw [w.frame _ (by
        unfold Bitmap.Region
        rw [alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
          (by omega : 16736256+4*i < 2^64)]
        omega),keep _ (.inl (.inr ?_))]
      rw [alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
        (by omega : 16736256+4*i < 2^64)]
      omega
    · intro x
      rw [w.frame _ (by split <;> unfold Bitmap.Region <;> decide),
        keep _ (.inl (.inl (by split <;> decide)))]
      exact live.target.tokens x
    · intro m eq
      refine ⟨⟨u,data,w.tables,eq⟩,?_⟩
      intro i hi y hy
      have cell : HalfDecode.Cell (HalfDecode.ptr i y) := ⟨i,hi,y,hy,rfl⟩
      have lo := cell.bounds.1
      rw [eq _ (.inr (show 4160 ≤ (HalfDecode.ptr i y).toNat by omega))]
      exact table i hi y hy
  obtain ⟨_,path⟩ := join
  exact ⟨_,.steps r path⟩

/-- The paid-only interface now provides HT0 counts at every admission.
Its other obligations, including the visits themselves, remain explicit. -/
theorem Chosen.cost_table {Out : Type} {T : Tariff}
    {visit : SaltWire.Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
    {blocks : Nat}
    (sk : SecretKey) (m : Message) (h : Hash) (fee : T.skip = 1)
    (tree : let z := initialState images2752 .sign (sk,m)
            ∀ u, Entry.Invocation sk m z u →
              Piece image h (fun t => t.pc = 0x1010 ∧ (t.getReg .x10 ≠ 0 → Chosen z mark t))
                u blocks)
    (fits : blocks + 1 ≤ T.setup)
    (paid : let z := initialState images2752 .sign (sk,m)
            PaidOnly z h mark (withCounts z h) (bridge2 T mark visit m z (SaltWire.hide z h))) :
    let z := initialState images2752 .sign (sk,m)
    (evalWithAnswerFn h (images2752.run .sign (sk,m))).compressions ≤
      PaidSign.count z h (2^25) 26 (bridge2 T mark visit m z (SaltWire.hide z h)) := by
  apply PaidOnly.cost sk m h fee (records_withCounts _ _) _ paid
  refine Entry.startup sk m tree ?_ fits
  intro t _ _ chosen
  obtain ⟨u,j,c,_,_,run,ht0,counted⟩ := chosen.run_table
  refine ⟨_,.steps run (counted.first_of_high (BeforeSeed.initial (sk,m)) h ?_)⟩
  intro v frame live
  exact live.add_counts ((HalfDecode.from_counts ht0).preserve
    (fun a ha => frame a (by have := ha.bounds; omega)))

#print axioms Chosen.cost_table
#print axioms Paying.ht0
#print axioms records_withCounts
#print axioms Chosen.execute_table
#print axioms Live.ht0_frame
#print axioms Live.failed_table
end Scan
end Alias29.U2752.Signer
