module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_monomial

public noncomputable section

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open MonoidalCategory

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- For an action of a smooth affine complex group of finite presentation identified with a standard torus on a DM stack with DM action and triple products, let two coordinate maps to the standard products have the prescribed first coordinates on the action product and the outer factor of the triple product. The pulled-back Laurent monomials act by natural automorphisms of all modules, evaluating to the identity at the unit and multiplying across the two faces. -/
theorem dmOrbitFaces {X : StackOver (Spec (CommRingCat.of ℂ))}
    (hX : IsDeligneMumford X.X)
    (T : Grp (Over (Spec (.of ℂ))))
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (a : DmStackGroupAction (G := T.X) X.X X.toBase)
    (hp : IsDeligneMumford (groupSchemeActionProduct T.X X).X)
    (ht : IsDeligneMumford (tripDom (G := T.X) X.toBase)) (r : ℕ)
    (φ : T ≅ splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))) :
    let V := splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))
    let W := groupSchemeActionProduct T.X X
    let D₀ := Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker
    ∀ (k : StackInGroupoids.Hom W.X (groupSchemeActionProduct V.X X).X)
      (j : StackInGroupoids.Hom (tripDom (G := T.X) X.toBase) (groupSchemeActionProduct V.X W).X),
      Pseudofunctor.StrongTrans.vcomp k (actFst (G:=V.X) X.toBase) =
        Pseudofunctor.StrongTrans.vcomp (actFst (G:=T.X) X.toBase)
          (schemeStackMap φ.hom.hom.hom.left) →
      Pseudofunctor.StrongTrans.vcomp j (actFst (G:=V.X) W.toBase) =
        Pseudofunctor.StrongTrans.vcomp D₀
          (Pseudofunctor.StrongTrans.vcomp k (actFst (G:=V.X) X.toBase)) →
    let K := dmModulePullback k (groupSchemeActionProduct_isDeligneMumford V X hX) hp
    let J := dmModulePullback j (groupSchemeActionProduct_isDeligneMumford V W hp) ht
    let I : Type := TauCeti.SplitTorus.characterGroup (Fin r)
    let U := dmModulePullback a.unitMap hp hX
    let M := dmModulePullback a.mulWhisker hp ht
    let D := dmModulePullback (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) hp ht
    let R' := dmModulePullback a.faceDrop hp ht
    let C := DifferentialStackModules (groupSchemeActionProduct T.X X).X
    let Z := DifferentialStackModules (tripDom (G := T.X) X.toBase)
    ∃ (c : I → (𝟭 C ≅ 𝟭 C)) (z y : I → (𝟭 Z ≅ 𝟭 Z)),
      (∀ i N, U.map ((c i).hom.app N) = 𝟙 (U.obj N)) ∧
      (∀ i N, D.map ((c i).hom.app N) = (z i).hom.app (D.obj N)) ∧
      (∀ i N, R'.map ((c i).hom.app N) = (y i).hom.app (R'.obj N)) ∧
      (∀ i N, M.map ((c i).hom.app N) = (z i).hom.app (M.obj N) ≫ (y i).hom.app (M.obj N)) ∧
      (∀ (i : TauCeti.SplitTorus.characterGroup (Fin r))
        (N : DifferentialStackModules (groupSchemeActionProduct V.X X).X),
        K.map ((λ_ N).inv ≫ (splitTorusMonomialMultiplication X i ▷ N) ≫ (λ_ N).hom) =
          (c i).hom.app (K.obj N)) ∧
      (∀ (i : TauCeti.SplitTorus.characterGroup (Fin r))
        (N : DifferentialStackModules (groupSchemeActionProduct V.X W).X),
        J.map ((λ_ N).inv ≫ (splitTorusMonomialMultiplication W i ▷ N) ≫ (λ_ N).hom) =
          (z i).hom.app (J.obj N)) := by
  classical
  intro V W D₀ k j hk_fst hj_fst K J I U M D R' C Z
  let f_c : StackInGroupoids.Hom W.X (schemeStack V.X.left) :=
    Pseudofunctor.StrongTrans.vcomp k (actFst (G := V.X) X.toBase)
  let f_z : StackInGroupoids.Hom (tripDom (G := T.X) X.toBase)
      (schemeStack V.X.left) :=
    Pseudofunctor.StrongTrans.vcomp j (actFst (G := V.X) W.toBase)
  let f_y : StackInGroupoids.Hom (tripDom (G := T.X) X.toBase)
      (schemeStack V.X.left) :=
    Pseudofunctor.StrongTrans.vcomp a.faceDrop f_c
  let c : I → (𝟭 C ≅ 𝟭 C) := fun i =>
    let χ : Fin r → ℤ := i
    unitScalarNatIso (dmMonomialEndo f_c χ) (dmMonomialEndo f_c (-χ))
      (dmMonomialEndo_mul_neg f_c χ).1 (dmMonomialEndo_mul_neg f_c χ).2
  let z : I → (𝟭 Z ≅ 𝟭 Z) := fun i =>
    let χ : Fin r → ℤ := i
    unitScalarNatIso (dmMonomialEndo f_z χ) (dmMonomialEndo f_z (-χ))
      (dmMonomialEndo_mul_neg f_z χ).1 (dmMonomialEndo_mul_neg f_z χ).2
  let y : I → (𝟭 Z ≅ 𝟭 Z) := fun i =>
    let χ : Fin r → ℤ := i
    unitScalarNatIso (dmMonomialEndo f_y χ) (dmMonomialEndo f_y (-χ))
      (dmMonomialEndo_mul_neg f_y χ).1 (dmMonomialEndo_mul_neg f_y χ).2
  have h_c_app : ∀ (i : I) (N : C),
      (c i).hom.app N = unitScalar (dmMonomialEndo f_c (i : Fin r → ℤ)) N := by
    intro i N
    dsimp only [c]
    exact unitScalarNatIso_hom_app _ _ _ _ N
  have h_z_app : ∀ (i : I) (N : Z),
      (z i).hom.app N = unitScalar (dmMonomialEndo f_z (i : Fin r → ℤ)) N := by
    intro i N
    dsimp only [z]
    exact unitScalarNatIso_hom_app _ _ _ _ N
  have h_y_app : ∀ (i : I) (N : Z),
      (y i).hom.app N = unitScalar (dmMonomialEndo f_y (i : Fin r → ℤ)) N := by
    intro i N
    dsimp only [y]
    exact unitScalarNatIso_hom_app _ _ _ _ N
  have hunit : ∀ χ : Fin r → ℤ,
      dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp a.unitMap f_c) χ = 𝟙 _ :=
    fun χ => dmOrbitFaces_unit_monomial hX T a hp r φ k hk_fst χ
  have hmul : ∀ χ : Fin r → ℤ,
      dmMonomialEndo f_z χ ≫ dmMonomialEndo f_y χ =
        dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp a.mulWhisker f_c) χ := by
    intro χ
    have h := dmOrbitFaces_mul_monomial hX T a hp ht r φ k hk_fst χ
    have hz_eq : f_z = Pseudofunctor.StrongTrans.vcomp D₀ f_c := hj_fst
    rw [hz_eq]
    exact h
  refine ⟨c, z, y, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i N
    rw [h_c_app i N]
    change (dmModulePullback a.unitMap hp hX).map
      ((λ_ N).inv ≫ (dmMonomialEndo f_c (i : Fin r → ℤ) ▷ N) ≫ (λ_ N).hom) =
      𝟙 ((dmModulePullback a.unitMap hp hX).obj N)
    rw [dmModulePullback_map_dmMonomialEndo (g := a.unitMap) hp hX f_c
      (i : Fin r → ℤ) N]
    rw [hunit (i : Fin r → ℤ)]
    exact unitScalar_id _
  · intro i N
    rw [h_c_app i N]
    change (dmModulePullback D₀ hp ht).map
      (unitScalar (dmMonomialEndo f_c (i : Fin r → ℤ)) N) =
      (z i).hom.app ((dmModulePullback D₀ hp ht).obj N)
    rw [dmModulePullback_map_dmMonomialEndo (g := D₀) hp ht f_c
      (i : Fin r → ℤ) N]
    rw [show Pseudofunctor.StrongTrans.vcomp D₀ f_c = f_z from hj_fst.symm]
    exact (h_z_app i _).symm
  · intro i N
    rw [h_c_app i N]
    change (dmModulePullback a.faceDrop hp ht).map
      (unitScalar (dmMonomialEndo f_c (i : Fin r → ℤ)) N) =
      (y i).hom.app ((dmModulePullback a.faceDrop hp ht).obj N)
    rw [dmModulePullback_map_dmMonomialEndo (g := a.faceDrop) hp ht f_c
      (i : Fin r → ℤ) N]
    exact (h_y_app i _).symm
  · intro i N
    rw [h_c_app i N]
    change (dmModulePullback a.mulWhisker hp ht).map
      (unitScalar (dmMonomialEndo f_c (i : Fin r → ℤ)) N) =
      (z i).hom.app ((dmModulePullback a.mulWhisker hp ht).obj N) ≫
        (y i).hom.app ((dmModulePullback a.mulWhisker hp ht).obj N)
    rw [dmModulePullback_map_dmMonomialEndo (g := a.mulWhisker) hp ht f_c
      (i : Fin r → ℤ) N]
    rw [← hmul (i : Fin r → ℤ)]
    change unitScalar (dmMonomialEndo f_z (i : Fin r → ℤ) ≫
      dmMonomialEndo f_y (i : Fin r → ℤ)) (M.obj N) = _
    rw [← leftUnitorScalar_comp]
    rw [h_z_app i (M.obj N), h_y_app i (M.obj N)]
  · intro i N
    have h := dmModulePullback_map_splitTorusMonomial X
      (groupSchemeActionProduct_isDeligneMumford V X hX) hp k
      (i : Fin r → ℤ) N
    rw [h_c_app i (K.obj N)]
    exact h
  · intro i N
    have h := dmModulePullback_map_splitTorusMonomial W
      (groupSchemeActionProduct_isDeligneMumford V W hp) ht j
      (i : Fin r → ℤ) N
    rw [h_z_app i (J.obj N)]
    exact h

end HodgeAtoms

