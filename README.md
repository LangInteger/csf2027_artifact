# End-to-End Guarantees for Compartmentalized Safety Critical Software

## 1 Artifact Descripiton

This is the artifact for the S&P 2027 paper under review: End-to-End Guarantees for Compartmentalized Safety Critical Software. The artifact includes the mechanized proof based on Simuliris and our case study using both Frama-C wp and Frama-C RPP. The directory structure is as follows:

```text
|-- sp2027_artifact
    |-- case_study                                  # Case studies
        |-- uberXMHF                                # The case study on the uberXMHF TEE
        |-- optee                                   # The case study on the OPTEE Trusted Application
    |-- formalization                               # Mechanized proof in Simuliris
        |-- doc/appendix.pdf                        # The doc describes how we have extended Simuliris to support external call
        |-- theory                                  # All the rocq code
            |-- simulang                            # The SimuLangExt we extend from SimuLang
                |-- simple_inv/lang_core.v.         # Theorem 1 of the paper: preservation_of_respecting_the_specs
                |-- simple_inv/lang_core_helper.v   # Lemma 2/3 of the paper: log_rel_seq_while_seq / log_rel_seq_extcall_store_seq
```

## 2 Getting Started

### 2.1 Formalization

- 1 Follow the environment setup description at `/formalization/README.md` to setup Rocq/Iris environment
- 2 Inside the `formalization` directory, run `make` and proof check will pass with the following output

    ```text
    foo@8bar formalization % make
    COQLINT
    ROCQ compile theories/logic/satisfiable.v
    ROCQ compile theories/simulation/language.v
    ROCQ compile theories/simulation/fairness.v
    ROCQ compile theories/simulation/behavior_extn.v
    ROCQ compile theories/simulation/simulation.v
    ROCQ compile theories/simulation/slsls.v
    ROCQ compile theories/simulation/gen_log_rel.v
    ROCQ compile theories/simulation/closed_sim.v
    ROCQ compile theories/simulation/fairness_adequacy.v
    ROCQ compile theories/simulation/adequacy_extn.v
    ROCQ compile theories/simulation/lifting.v
    ROCQ compile theories/playground/fixpoints.v
    ROCQ compile theories/playground/language.v
    ROCQ compile theories/playground/pure_threadpool_sim.v
    ROCQ compile theories/simulang/base.v
    ROCQ compile theories/simulang/locations.v
    ROCQ compile theories/simulang/lang.v
    ROCQ compile theories/simulang/wf.v
    ROCQ compile theories/simulang/logical_heap.v
    ROCQ compile theories/base_logic/gen_sim_prog.v
    ROCQ compile theories/simulang/notation.v
    ROCQ compile theories/simulang/tactics.v
    ROCQ compile theories/simulang/class_instances.v
    ROCQ compile theories/simulang/primitive_laws.v
    ROCQ compile theories/simulang/proofmode.v
    ROCQ compile theories/simulang/gen_val_rel.v
    ROCQ compile theories/simulang/gen_refl.v
    ROCQ compile theories/simulang/globalbij.v
    ROCQ compile theories/simulang/log_rel_structural.v
    ROCQ compile theories/simulang/pure_refl.v
    ROCQ compile theories/base_logic/gen_sim_heap.v
    ROCQ compile theories/simulang/heapbij.v
    ROCQ compile theories/simulang/behavior_extn.v
    ROCQ compile theories/simulang/gen_adequacy_extn.v
    ROCQ compile theories/simulang/simple_inv/inv.v
    ROCQ compile theories/simulang/hoare.v
    ROCQ compile theories/simulang/examples/sum.v
    ROCQ compile theories/simulang/simple_inv/refl.v
    ROCQ compile theories/simulang/simple_inv/adequacy_extn.v
    ROCQ compile theories/simulang/simple_inv/examples/heap_test.v
    ROCQ compile theories/simulang/simple_inv/examples/reorder_malloc.v
    ROCQ compile theories/simulang/simple_inv/examples/while.v
    ROCQ compile theories/simulang/simple_inv/examples/derived.v
    ROCQ compile theories/simulang/simple_inv/examples/paper.v
    ROCQ compile theories/base_logic/gen_heap_bij.v
    ROCQ compile theories/simulang/simple_inv/lang_core.v
    ROCQ compile theories/simulang/simple_inv/lang_core_helper.v
    ```

### 2.2 Case Study
