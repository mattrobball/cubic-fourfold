module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace HodgeAtoms

/-- For a finite dominant morphism `f : X ⟶ Y` of integral schemes, the function field of `X` is
finite-dimensional over that of `Y`, and the generic stalk of `f_* O_X` has that same dimension
over the function field of `Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.finite_curve_degree_projection.pushforward_generic_stalk_rank"]
theorem pushforward_generic_stalk_rank
    {X Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] (f : X ⟶ Y) [IsFinite f] [IsDominant f] :
    letI : Algebra Y.functionField X.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom.toAlgebra
    let F := (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)
    letI : Module Y.functionField
        (↑(TopCat.Presheaf.stalk ((Scheme.Modules.toPresheafOfModules Y).obj F).presheaf
          (genericPoint Y))) :=
      (inferInstance : Module (Y.presheaf.stalk (genericPoint Y))
        (↑(TopCat.Presheaf.stalk
          (PresheafOfModules.presheaf
            (show PresheafOfModules (Y.presheaf ⋙ forget₂ CommRingCat RingCat) from
              (Scheme.Modules.toPresheafOfModules Y).obj F))
          (genericPoint Y))))
    FiniteDimensional Y.functionField X.functionField ∧
      FiniteDimensional Y.functionField
        (↑(TopCat.Presheaf.stalk ((Scheme.Modules.toPresheafOfModules Y).obj F).presheaf
          (genericPoint Y))) ∧
      Module.finrank Y.functionField
          (↑(TopCat.Presheaf.stalk ((Scheme.Modules.toPresheafOfModules Y).obj F).presheaf
            (genericPoint Y))) =
        Module.finrank Y.functionField X.functionField := by
  intro F
  letI : Algebra Y.functionField X.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom.toAlgebra
  letI : Module Y.functionField
      (↑(TopCat.Presheaf.stalk ((Scheme.Modules.toPresheafOfModules Y).obj F).presheaf
        (genericPoint Y))) :=
    (inferInstance : Module (Y.presheaf.stalk (genericPoint Y))
      (↑(TopCat.Presheaf.stalk
        (PresheafOfModules.presheaf
          (show PresheafOfModules (Y.presheaf ⋙ forget₂ CommRingCat RingCat) from
            (Scheme.Modules.toPresheafOfModules Y).obj F))
        (genericPoint Y))))
  have hffm : ∀ (U : Y.Opens) (hU : genericPoint Y ∈ U) (hX : genericPoint X ∈ f ⁻¹ᵁ U)
      (a : Γ(Y, U)), (AlgebraicGeometry.Scheme.Hom.functionFieldMap f) (Y.presheaf.germ U (genericPoint Y) hU a) =
        X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) hX (f.app U a) := by
    intro U hU hX a
    haveI : Nonempty U := ⟨⟨_, hU⟩⟩
    haveI : Nonempty (f ⁻¹ᵁ U) := ⟨⟨_, hX⟩⟩
    exact congr($(f.germToFunctionField_functionFieldMap U).hom a)
  let P := ((Scheme.Modules.toPresheafOfModules Y).obj F).presheaf
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ↑(TopCat.Presheaf.stalk P (genericPoint Y)) →+ X.functionField,
      ∀ (U : Y.Opens) (hU : genericPoint Y ∈ U) (hX : genericPoint X ∈ f ⁻¹ᵁ U)
        (s : Γ(X, f ⁻¹ᵁ U)),
        ψ (TopCat.Presheaf.germ P U (genericPoint Y) hU s) =
          X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) hX s := by
    have hmem (U : OpenNhds (genericPoint Y)) : genericPoint X ∈ f ⁻¹ᵁ U.1 := by
      change f (genericPoint X) ∈ U.1
      rw [f.genericPoint_eq_of_isDominant]
      exact U.2
    let c : Limits.Cocone ((OpenNhds.inclusion (genericPoint Y)).op ⋙ P) :=
      { pt := AddCommGrpCat.of X.functionField
        ι :=
          { app := fun U => AddCommGrpCat.ofHom
              (X.presheaf.germ (f ⁻¹ᵁ U.unop.1) (genericPoint X) (hmem U.unop)).hom.toAddMonoidHom
            naturality := by
              intro U V i
              ext s
              exact X.presheaf.germ_res_apply _ _ _ s } }
    refine ⟨(Limits.colimit.desc _ c).hom, fun U hU hX s => ?_⟩
    exact congrArg (fun φ => φ.hom s) (Limits.colimit.ι_desc c (op ⟨U, hU⟩))
  have hmem (U : Y.Opens) (hU : genericPoint Y ∈ U) : genericPoint X ∈ f ⁻¹ᵁ U := by
    change f (genericPoint X) ∈ U
    rwa [f.genericPoint_eq_of_isDominant]
  have hsmul : ∀ (r : Y.functionField) (m : ↑(TopCat.Presheaf.stalk P (genericPoint Y))),
      ψ (r • m) = r • ψ m := by
    intro r m
    obtain ⟨U, hU, a, rfl⟩ := Y.presheaf.exists_germ_eq r
    obtain ⟨V, hV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq P m
    let W : Y.Opens := U ⊓ V
    have hW : genericPoint Y ∈ W := ⟨hU, hV⟩
    let a' : Γ(Y, W) := Y.presheaf.map (homOfLE inf_le_left : W ⟶ U).op a
    let t' : Γ(X, f ⁻¹ᵁ W) := P.map (homOfLE inf_le_right : W ⟶ V).op t
    have ha : Y.presheaf.germ U _ hU a = Y.presheaf.germ W _ hW a' :=
      (Y.presheaf.germ_res_apply (homOfLE inf_le_left : W ⟶ U) _ hW a).symm
    have ht : TopCat.Presheaf.germ P V _ hV t = TopCat.Presheaf.germ P W _ hW t' :=
      (TopCat.Presheaf.germ_res_apply P (homOfLE inf_le_right : W ⟶ V) _ hW t).symm
    rw [ha, ht]
    have hg := PresheafOfModules.germ_smul
      (show PresheafOfModules (Y.presheaf ⋙ forget₂ CommRingCat RingCat) from
        (Scheme.Modules.toPresheafOfModules Y).obj F) (genericPoint Y) W hW a' t'
    refine (congrArg ψ hg.symm).trans ?_
    refine (hψ W hW (hmem W hW) (f.app W a' * t')).trans ?_
    rw [map_mul, ← hffm W hW (hmem W hW) a', hψ W hW (hmem W hW) t']
    rfl
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    obtain ⟨V, hV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq P m
    have hm' := (hψ V hV (hmem V hV) t).symm.trans hm
    have ht : t = 0 := germ_injective_of_isIntegral X (genericPoint X) (hmem V hV)
      (hm'.trans (map_zero _).symm)
    subst ht
    exact map_zero _
  obtain ⟨U, hUa, hU, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := genericPoint Y) (U := ⊤) trivial
  have hVa : IsAffineOpen (f ⁻¹ᵁ U) := hUa.preimage f
  haveI : Nonempty U := ⟨⟨_, hU⟩⟩
  haveI : Nonempty (f ⁻¹ᵁ U) := ⟨⟨_, hmem U hU⟩⟩
  letI algAB : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  haveI : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := f.finite_app U hUa
  haveI := functionField_isFractionRing_of_isAffineOpen X (f ⁻¹ᵁ U) hVa
  let gm : Γ(X, f ⁻¹ᵁ U) →+* X.functionField :=
    (X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) (hmem U hU)).hom
  have hgm_alg : ∀ b, gm b = algebraMap Γ(X, f ⁻¹ᵁ U) X.functionField b := fun _ => rfl
  have hgm_smul : ∀ (a : Γ(Y, U)) (x : Γ(X, f ⁻¹ᵁ U)),
      gm (a • x) = Y.presheaf.germ U _ hU a • gm x := by
    intro a x
    rw [Algebra.smul_def, map_mul]
    change gm (f.app U a) * gm x = (AlgebraicGeometry.Scheme.Hom.functionFieldMap f) (Y.presheaf.germ U _ hU a) * gm x
    rw [hffm U hU (hmem U hU) a]
  have hform : ∀ y : X.functionField, ∃ (r : Y.functionField) (b : Γ(X, f ⁻¹ᵁ U)),
      y = r • gm b := by
    intro y
    obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X, f ⁻¹ᵁ U)) y
    have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
    obtain ⟨c', d, hd, h⟩ :=
      Algebra.IsAlgebraic.exists_smul_eq_mul Γ(Y, U) (1 : Γ(X, f ⁻¹ᵁ U)) hc0
    have hdg : Y.presheaf.germ U _ hU d ≠ 0 := fun h0 =>
      hd (germ_injective_of_isIntegral Y _ hU (h0.trans (map_zero _).symm))
    have hkey : gm c * gm c' = Y.presheaf.germ U _ hU d • (1 : X.functionField) := by
      rw [← map_mul, ← h, hgm_smul, map_one]
    have hunit : (Y.presheaf.germ U _ hU d • (1 : X.functionField)) ≠ 0 := by
      rw [Algebra.smul_def, mul_one]
      exact (algebraMap Y.functionField X.functionField).injective.ne_iff.mpr hdg |>.trans_eq
        (map_zero _)
    have hc'0 : gm c' ≠ 0 := fun h0 => hunit (by rw [← hkey, h0, mul_zero])
    have hcg : gm c ≠ 0 := fun h0 => hunit (by rw [← hkey, h0, zero_mul])
    refine ⟨(Y.presheaf.germ U _ hU d)⁻¹, b * c', ?_⟩
    rw [Algebra.smul_def, map_inv₀, map_mul]
    have hdX : algebraMap Y.functionField X.functionField (Y.presheaf.germ U _ hU d) =
        gm c * gm c' := by
      rw [hkey, Algebra.smul_def, mul_one]
    rw [hdX, ← hgm_alg, ← hgm_alg]
    field_simp
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨r, b, rfl⟩ := hform y
    refine ⟨r • TopCat.Presheaf.germ P U (genericPoint Y) hU b, ?_⟩
    rw [hsmul, hψ U hU (hmem U hU)]
  let e : (↑(TopCat.Presheaf.stalk P (genericPoint Y))) ≃ₗ[Y.functionField] X.functionField :=
    { AddEquiv.ofBijective ψ ⟨hinj, hsurj⟩ with
      map_smul' := fun r m => hsmul r m }
  have hfd : FiniteDimensional Y.functionField X.functionField := by
    classical
    obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule Γ(Y, U) Γ(X, f ⁻¹ᵁ U)).FG)
    refine ⟨⟨S.image gm, top_le_iff.mp ?_⟩⟩
    rintro y -
    obtain ⟨r, b, rfl⟩ := hform y
    refine Submodule.smul_mem _ r ?_
    have hb : b ∈ Submodule.span Γ(Y, U) (S : Set Γ(X, f ⁻¹ᵁ U)) := hS ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (by simpa using ⟨x, hx, rfl⟩)
    | zero => simp
    | add x z _ _ hx hz => rw [map_add]; exact Submodule.add_mem _ hx hz
    | smul a x _ hx => rw [hgm_smul]; exact Submodule.smul_mem _ _ hx
  exact ⟨hfd, Module.Finite.equiv e.symm, e.finrank_eq⟩

end HodgeAtoms
