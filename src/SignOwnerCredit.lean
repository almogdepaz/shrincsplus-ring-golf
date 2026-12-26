import SignStoreOwner
import WordMem

/-! Read the literal owner offer credit on any execution of the known
setup length. Determinism identifies the endpoint with the one already
carrying the heap initialization and frame guarantees. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.Credit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2100000

variable {s t : MachineState} {h : Height}

private theorem same {u : MachineState} {n i j : Nat}
    (a : Steps image s n i t) (b : Steps image s n j u) : t = u := by
  induction a generalizing j u with
  | refl => cases b; rfl
  | step op run _ ih =>
    cases b with
    | step op' run' tail =>
      cases Option.some.inj (op.symm.trans op')
      cases Option.some.inj (run.symm.trans run')
      exact ih tail

private theorem selected (pc : s.pc = 0x7164) (base : s.getReg .x2 = 0x18d0)
    (height : s.getMem 4376 = h.value) :
    ∃ t, Steps image s h.selectCost h.selectCost t ∧ t.pc = h.call := by
  have code : CodeAt image 0x7164 (select4 ++ select5 ++ select6 ++ invalid) :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have a : CodeAt image 0x7164 select4 := CodeAt.sub code 0 5 (by decide)
  have b : CodeAt image 0x7178 select5 := CodeAt.sub code 5 2 (by decide)
  have c : CodeAt image 0x7180 select6 := CodeAt.sub code 7 2 (by decide)
  have r := symRun_sound four a s pc (by
    simp only [Result.obligs,four.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
    decide)
  let v := four.res.toState s
  let w := five.res.toState v
  have p : v.pc = (if h.value = 4 then 0x718c else 0x7178) := by
    simp only [v,Result.toState_pc,four.res,E.eval,BinOp.eval,CmpOp.eval,base,beq_iff_eq]
    rw [← height]
    rfl
  have x : v.getReg .x8 = h.value := by
    simp only [v,Result.toState_getReg,four.res,RegFile.get,E.eval,BinOp.eval,base]
    rw [← height]
    rfl
  have q : w.pc = (if h.value = 5 then 0x7244 else 0x7180) := by
    simp only [w,Result.toState_pc,five.res,E.eval,CmpOp.eval,beq_iff_eq]
    rw [← x]
    rfl
  have y : w.getReg .x8 = h.value := x
  have z : (six.res.toState w).pc = (if h.value = 6 then 0x72fc else 0x7188) := by
    simp only [Result.toState_pc,six.res,E.eval,CmpOp.eval,beq_iff_eq]
    rw [← y]
    rfl
  cases h
  · exact ⟨_,r,p.trans rfl⟩
  · exact ⟨_,r.trans (symRun_sound five b v (p.trans rfl) True.intro),q.trans rfl⟩
  · exact ⟨_,(r.trans (symRun_sound five b v (p.trans rfl) True.intro)).trans
      (symRun_sound six c w (q.trans rfl) True.intro),z.trans rfl⟩

private theorem enter (pc : s.pc = h.call) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = h.entry := by
  have op := CodeAt.fetch_at (wrapper_at h) 0 h.jal rfl s (pc.trans (BitVec.add_zero _).symm)
  cases h
  · have r := Steps.of_jal_ra (off := 0x334) (op.trans rfl)
    rw [pc] at r
    exact ⟨_,r,rfl⟩
  · have r := Steps.of_jal_ra (off := 0x9e4) (op.trans rfl)
    rw [pc] at r
    exact ⟨_,r,rfl⟩
  · have r := Steps.of_jal_ra (off := 0x1110) (op.trans rfl)
    rw [pc] at r
    exact ⟨_,r,rfl⟩

private theorem rows {rs : List Row} {p : Word} {i : Nat}
    (code : CodeAt image p (rowsCode rs i))
    (valid : rowsValid rs i) (pc : s.pc = p) (c : Cursor i s) (pos : 0 < i) :
    ∃ t, Steps image s (rowsCost rs i) (rowsCost rs i) t ∧
      t.pc = p + offset (rowsCode rs i).length ∧ t.getMem 0x100010 = s.getMem 0x100010 := by
  induction rs generalizing s p i with
  | nil => exact ⟨_,.refl s,pc.trans (BitVec.add_zero p).symm,rfl⟩
  | cons r rs ih =>
    rw [rowsCode] at code
    rw [rowsValid] at valid
    obtain ⟨a,b⟩ := splitCode code
    obtain ⟨u,q,e,d,f,_,_,_⟩ := Row.run_trace a valid.2.1 pc c pos valid.1
    obtain ⟨v,w,g,k⟩ := ih b valid.2.2 e d (by omega)
    refine ⟨v,q.trans w,?_,k.trans (f.mem _ (by decide))⟩
    rw [g,rowsCode,List.length_append,offset_add,BitVec.add_assoc]

private theorem write (pc : s.pc = h.entry) :
    ∃ t, Steps image s h.cost h.cost t ∧ t.getWord32 0x100010 = 722181 := by
  have code : CodeAt image h.entry h.code := by
    cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have valid : rowsValid h.rows 1 := by
    cases h <;> repeat' first | refine And.intro (by decide) ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,?_⟩ | exact True.intro
  obtain ⟨a,b⟩ := splitCode code
  obtain ⟨c,d⟩ := splitCode b
  have r := symRun_reloc beginTree (by decide) a s pc True.intro
  let v := beginTree.res.st.toState s (beginTree.res.pc.eval s + (h.entry - 0x1000#64))
  have vp : v.pc = h.entry + offset setup.length := by cases h <;> rfl
  obtain ⟨w,run,e,keep⟩ := rows c valid vp ⟨rfl,rfl⟩ (by decide)
  have read : w.getWord32 0x100010 = 722181 := by
    change extractWord32 (w.getMem 0x100010) 0 = _
    rw [keep]
    exact (WordMem.extractWord32_replaceWord32_same (s.getMem 0x100010) 722181).1
  cases h
  · exact ⟨_,(r.trans run).trans (symRun_sound endFour d w e True.intro),read⟩
  · exact ⟨_,(r.trans run).trans (symRun_sound endFive d w e True.intro),read⟩
  · exact ⟨_,(r.trans run).trans (symRun_sound endSix d w e True.intro),read⟩

theorem readback (pc : s.pc = 0x7164) (base : s.getReg .x2 = 0x18d0)
    (height : s.getMem 4376 = h.value) (run : Steps image s h.total h.total t) :
    t.getWord32 0x100010 = 722181 := by
  obtain ⟨v,a,p⟩ := selected pc base height
  obtain ⟨w,b,q⟩ := enter p
  obtain ⟨u,c,read⟩ := write q
  rw [same run ((a.trans b).trans c)]
  exact read

#print axioms readback
end Alias29.U2752.Signer.Scan.Stores.Owner.Credit
