module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_coproduct_is_iso.weight_proj_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-- The inclusion of a weight summand followed by its projection is the identity on sections. -/
theorem characterWeight_app_projection_app_summand
    {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ Spec (CommRingCat.of R))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (Over.mk p)]
    (E : X.Modules) [E.IsQuasicoherent]
    (L : @CoherentLinearizationGeneral (Spec (CommRingCat.of R))
      (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) inferInstance X p inferInstance E)
    (haq : (Over.forget (Spec (CommRingCat.of R))).map
        (ModObj.smul (M := Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (X := Over.mk p)) =
      (Over.forget (Spec (CommRingCat.of R))).map
        (snd (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) (U : X.Opens) (b : ℤ)
    (s : Γ((D.summand b).toSheafOfModules, U)) :
    Scheme.Modules.Hom.app (D.projection b) U
      (Scheme.Modules.Hom.app (D.summand b).ι U s) = s := by
  exact congrArg (fun φ => Scheme.Modules.Hom.app φ U s) (D.inclusion_projection b)

/-- A section over an affine open is the finite sum of its weight components. -/
theorem characterWeight_exists_finset_sum_app
    {K : Type} [Field K] {X : Scheme} (p : X ⟶ Spec (CommRingCat.of K))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk p)]
    (E : X.Modules) [E.IsQuasicoherent]
    (L : @CoherentLinearizationGeneral (Spec (CommRingCat.of K))
      (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) inferInstance X p inferInstance E)
    (haq : (Over.forget (Spec (CommRingCat.of K))).map
        (ModObj.smul (M := Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (X := Over.mk p)) =
      (Over.forget (Spec (CommRingCat.of K))).map
        (snd (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) (U : X.affineOpens) (m : Γ(E, U)) :
    ∃ t : Finset ℤ,
      (∀ c ∉ t, Scheme.Modules.Hom.app (D.projection c) (U : X.Opens) m = 0) ∧
      m = ∑ c ∈ t, Scheme.Modules.Hom.app (D.summand c).ι (U : X.Opens)
        (Scheme.Modules.Hom.app (D.projection c) (U : X.Opens) m) := by
  let _ : X.Over (Spec (CommRingCat.of K)) := ⟨p⟩
  let _ : Module K Γ(E, U) :=
    Module.compHom _ ((X.baseRingToStructurePresheaf K).app (Opposite.op (U : X.Opens))).hom
  obtain ⟨ρ, κ, -, -, -, hproj⟩ := D.on_affines
  let _ : TauCeti.Comodule K (MonoidAlgebra K (TauCeti.SplitTorus.characterGroup (Fin 1)))
      Γ(E, U) := ρ ⟨(U : X.Opens), U.2⟩
  obtain ⟨t, htvanish, ht⟩ := comodule_eq_sum_weightProj_rankOne (R := K) Γ(E, U) m
  have hproj' : ∀ c : ℤ,
      Scheme.Modules.Hom.app (D.summand c).ι (U : X.Opens)
        (Scheme.Modules.Hom.app (D.projection c) (U : X.Opens) m) =
      TauCeti.Comodule.weightProj K (TauCeti.SplitTorus.characterGroup (Fin 1))
        Γ(E, U) (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) c)) m :=
    fun c => hproj c ⟨(U : X.Opens), U.2⟩ m
  refine ⟨t, fun c hc => ?_, ?_⟩
  · have h0 : Scheme.Modules.Hom.app (D.summand c).ι (U : X.Opens)
        (Scheme.Modules.Hom.app (D.projection c) (U : X.Opens) m) = 0 := by
      rw [hproj' c]
      exact htvanish c hc
    have hcomp := characterWeight_app_projection_app_summand p E L haq D U c
      (Scheme.Modules.Hom.app (D.projection c) (U : X.Opens) m)
    rw [h0, map_zero] at hcomp
    exact hcomp.symm
  · nth_rewrite 1 [ht]
    exact Finset.sum_congr rfl fun c _ => (hproj' c).symm

end HodgeAtoms
