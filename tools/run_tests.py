"""Run unittest discovery in two processes on one CI runner."""
from concurrent.futures import ProcessPoolExecutor, as_completed
import io
import sys
import unittest


def run_suite(suite):
    # Keep verbose results and tracebacks together when two modules finish at once.
    log = io.StringIO()
    result = unittest.TextTestRunner(stream=log, verbosity=2).run(suite)
    return result.testsRun, result.wasSuccessful(), log.getvalue()


def main():
    loader = unittest.TestLoader()
    tests = loader.discover("tools")
    if loader.errors:
        # Failed imports may not be picklable. Report them and run the remaining tests.
        unittest.TextTestRunner(verbosity=2).run(tests)
        return 1
    if not tests.countTestCases():
        sys.exit("No tooling tests discovered")

    passed = True
    total = 0
    # Dispatch whole discovery groups, not individual cases: keep module/class fixtures intact.
    with ProcessPoolExecutor(max_workers=2) as pool:
        pending = [pool.submit(run_suite, group) for group in tests]
        for future in as_completed(pending):
            count, ok, log = future.result()
            sys.stderr.write(log)
            total += count
            if not ok:
                passed = False
    print(f"Ran {total} tooling tests: {'OK' if passed else 'FAILED'}", file=sys.stderr)
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
