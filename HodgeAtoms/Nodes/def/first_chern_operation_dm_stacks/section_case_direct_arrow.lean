module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.lift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

/-- Compatible section comparisons for the two ends of an arrow identify its
lift with the direct image of the corresponding étale arrow. -/
theorem nativeLift_arrow_iso_directImage {W : Scheme.{0}}
    {A B : W.Modules} (f : A ⟶ B)
    {C D : SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor))}
    (g : C ⟶ D)
    (a : ∀ U : W.Opens, Γ(A, U) ≃+ C.val.obj (op ((opensEtaleObjects W).obj U)))
    (b : ∀ U : W.Opens, Γ(B, U) ≃+ D.val.obj (op ((opensEtaleObjects W).obj U)))
    (h : ∀ (U : W.Opens) (s : Γ(A, U)),
      g.val.app (op ((opensEtaleObjects W).obj U)) (a U s) = b U (f.app U s))
    (ha : ∀ {U V : W.Opens} (i : U ⟶ V) (s : Γ(A, V)),
      C.val.map ((opensEtaleObjects W).map i).op (a V s) = a U (A.presheaf.map i.op s))
    (hb : ∀ {U V : W.Opens} (i : U ⟶ V) (s : Γ(B, V)),
      D.val.map ((opensEtaleObjects W).map i).op (b V s) = b U (B.presheaf.map i.op s))
    (sa : ∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(A, U)),
      a U (r • s) = chartRingSection (schemeStack W) ((opensEtaleObjects W).obj U)
        ((representedGlobalSectionsEvaluation U.toScheme).symm
          (W.restrictFunctorΓ.inv.app (op U) r)) • a U s)
    (sb : ∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(B, U)),
      b U (r • s) = chartRingSection (schemeStack W) ((opensEtaleObjects W).obj U)
        ((representedGlobalSectionsEvaluation U.toScheme).symm
          (W.restrictFunctorΓ.inv.app (op U) r)) • b U s) :
    Nonempty (Arrow.mk ((nativeZariskiModuleLift W).map f) ≅
      Arrow.mk ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism W)).map g)) := by
  let m := parallelPair f f
  let E := parallelPair g g
  let k : ∀ (j : WalkingParallelPair) (U : W.Opens),
      Γ(m.obj j, U) ≃+ (E.obj j).val.obj (op ((opensEtaleObjects W).obj U)) := by
    intro j
    cases j
    · exact a
    · exact b
  have hn : ∀ {i j : WalkingParallelPair} (p : i ⟶ j) (U : W.Opens) (s : Γ(m.obj i, U)),
      (E.map p).val.app (op ((opensEtaleObjects W).obj U)) (k i U s) =
        k j U ((m.map p).app U s) := by
    intro i j p U s
    cases p
    · exact h U s
    · exact h U s
    · rfl
  obtain ⟨e⟩ := nonempty_nativeZariskiModuleLift_iso_directImage m E k hn
    (by
      intro j U V i s
      cases j
      · exact ha i s
      · exact hb i s)
    (by
      intro j U r s
      cases j
      · exact (sa U r s).trans (congrArg (fun z => z • a U s)
          (chartRingSection_eq (schemeStack W) ((opensEtaleObjects W).obj U)
            ((representedGlobalSectionsEvaluation U.toScheme).symm
              (W.restrictFunctorΓ.inv.app (op U) r))))
      · exact (sb U r s).trans (congrArg (fun z => z • b U s)
          (chartRingSection_eq (schemeStack W) ((opensEtaleObjects W).obj U)
            ((representedGlobalSectionsEvaluation U.toScheme).symm
              (W.restrictFunctorΓ.inv.app (op U) r)))))
  exact ⟨Arrow.isoMk' _ _ (e.app WalkingParallelPair.zero) (e.app WalkingParallelPair.one)
    (e.hom.naturality WalkingParallelPairHom.left).symm⟩

end HodgeAtoms.Stack
