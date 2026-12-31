module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_coproduct_is_iso.weight_proj_sum

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "H[" R "]" => MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))
local notation "χ" b => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)

/-- In any affine chart of the projective bundle, some weight summand has a section over the chart
open that does not vanish at the chart point. -/
theorem exists_summandSection_notMem_chart
    {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ Spec (CommRingCat.of R))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (Over.mk p)]
    (E : X.Modules) [E.IsQuasicoherent]
    (L : @CoherentLinearizationGeneral (Spec (CommRingCat.of R))
      (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) inferInstance X p inferInstance E)
    (haq : (Over.forget (Spec (CommRingCat.of R))).map
        (ModObj.smul (M := Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (X := Over.mk p)) =
      (Over.forget (Spec (CommRingCat.of R))).map
        (snd (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq)
    (U : X.affineOpens) (q : affineProjectiveBundle Γ(X, U) Γ(E, U)) :
    ∃ (b : ℤ) (s : Γ((D.summand b).toSheafOfModules, U)),
      SymmetricAlgebra.ι Γ(X, U) Γ(E, U)
        (Scheme.Modules.Hom.app (D.summand b).ι U s) ∉ q.asHomogeneousIdeal.toIdeal := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : Γ(E, U),
      SymmetricAlgebra.ι Γ(X, U) Γ(E, U) w ∉ q.asHomogeneousIdeal.toIdeal := by
    by_contra h
    push_neg at h
    have hspan : Ideal.span (Set.range ⇑(SymmetricAlgebra.ι Γ(X, U) Γ(E, U))) ≤
        q.asHomogeneousIdeal.toIdeal := by
      rw [Ideal.span_le]
      rintro x ⟨y, rfl⟩
      exact h y
    have hirr : (HomogeneousIdeal.irrelevant
        (SymmetricAlgebra.grading Γ(X, U) Γ(E, U))).toIdeal ≤
        q.asHomogeneousIdeal.toIdeal :=
      (SymmetricAlgebra.irrelevant_le_span_ι (R := Γ(X, U)) (M := Γ(E, U))).trans hspan
    have hle : HomogeneousIdeal.irrelevant
        (SymmetricAlgebra.grading Γ(X, U) Γ(E, U)) ≤ q.asHomogeneousIdeal :=
      toIdeal_le_toIdeal_iff.mp hirr
    exact (show ProjectiveSpectrum (SymmetricAlgebra.grading Γ(X, U) Γ(E, U)) from
      q).not_irrelevant_le hle
  letI : X.Over (S[R]) := ⟨p⟩
  letI : Module Γ(X, U) (E.val.obj (op (U : X.Opens))) :=
    (E.val.obj (op (U : X.Opens))).isModule
  letI : Module R (E.val.obj (op (U : X.Opens))) :=
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op (U : X.Opens))).hom
  obtain ⟨ρ, _κ, _hκ, _hL, _hrange, hproj⟩ := D.on_affines
  let Ua : {V : X.Opens // IsAffineOpen V} := ⟨(U : X.Opens), U.2⟩
  letI : TauCeti.Comodule R (H[R]) (E.val.obj (op (U : X.Opens))) := ρ Ua
  letI : Module R Γ(E, U) :=
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op (U : X.Opens))).hom
  letI : TauCeti.Comodule R (H[R]) Γ(E, U) := ρ Ua
  obtain ⟨t, _ht0, ht⟩ := comodule_eq_sum_weightProj_rankOne (R := R) Γ(E, U) w
  by_contra hcon
  push_neg at hcon
  apply hw
  have hsum : SymmetricAlgebra.ι Γ(X, U) Γ(E, U) w =
      ∑ b ∈ t, SymmetricAlgebra.ι Γ(X, U) Γ(E, U)
        (Scheme.Modules.Hom.app (D.summand b).ι U
          (Scheme.Modules.Hom.app (D.projection b) U w)) := by
    have h1 := congrArg (SymmetricAlgebra.ι Γ(X, U) Γ(E, U)) ht
    rw [map_sum] at h1
    refine h1.trans (Finset.sum_congr rfl fun b _ => ?_)
    exact congrArg _ (hproj b Ua w).symm
  rw [hsum]
  exact Ideal.sum_mem _ fun b _ => hcon b _

end HodgeAtoms
