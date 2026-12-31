module

public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.pullback_nonvanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- For an invertible sheaf `M` on a scheme `T` and a morphism `φ : 𝒪_T ⟶ M`, `φ` is an
isomorphism if and only if the nonvanishing locus of `φ(1)` is all of `T`. -/
theorem unitHom_isIso_iff_nonvanishingLocus_eq_top {T : Scheme.{u}} (M : T.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T M]
    (φ : 𝟙_ T.Modules ⟶ M) :
    IsIso φ ↔ Scheme.Modules.nonvanishingLocus M (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M φ) = ⊤ := by
  let s : Γ(M, ⊤) := AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M φ
  have hφ : φ = (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M).symm s :=
    ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M).symm_apply_apply φ).symm
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app, eq_top_iff,
    Scheme.Modules.le_nonvanishingLocus_iff s (𝟙 ⊤)]
  have happ (U : T.Opens) (i : U ⟶ ⊤) (r : Γ(T, U)) :
      φ.app U r = r • M.presheaf.map (i ≫ 𝟙 ⊤).op s := by
    rw [Subsingleton.elim (i ≫ 𝟙 ⊤) U.leTop, hφ]
    exact Scheme.Modules.unitHomEquivTop_symm_val_app M s U r
  constructor
  · intro h U i
    have hbij : Function.Bijective (fun r : Γ(T, U) ↦ φ.app U r) :=
      (ConcreteCategory.isIso_iff_bijective (φ.app U)).mp (h U)
    have heq : (fun r : Γ(T, U) ↦ r • M.presheaf.map (i ≫ 𝟙 ⊤).op s) =
        fun r : Γ(T, U) ↦ φ.app U r := funext fun r => (happ U i r).symm
    rw [heq]
    exact hbij
  · intro h U
    refine (ConcreteCategory.isIso_iff_bijective (φ.app U)).mpr ?_
    change Function.Bijective (fun r : Γ(T, U) ↦ φ.app U r)
    have heq : (fun r : Γ(T, U) ↦ φ.app U r) =
        fun r : Γ(T, U) ↦ r • M.presheaf.map (U.leTop ≫ 𝟙 ⊤).op s :=
      funext fun r => happ U U.leTop r
    rw [heq]
    exact h U U.leTop

/-- For a morphism `φ : 𝒪_T ⟶ M` into an invertible sheaf `M` on `T` and any morphism of schemes
`g : T' ⟶ T`, the pullback `g^* φ` is an isomorphism if and only if `g` factors topologically
through the nonvanishing locus of `φ(1)`. -/
theorem unitHom_pullback_isIso_iff_range_subset {T' T : Scheme.{u}} (g : T' ⟶ T) (M : T.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T M]
    (φ : 𝟙_ T.Modules ⟶ M) :
    IsIso ((Scheme.Modules.pullback g).map φ) ↔
      Set.range g ⊆ (Scheme.Modules.nonvanishingLocus M (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M φ) : Set T) := by
  let M' : InvertibleSheaf T' := (InvertibleSheaf.pullback g).obj ⟨M, ‹_›⟩
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T' ((Scheme.Modules.pullback g).obj M) := by
    rw [← InvertibleSheaf.pullback_obj_obj g ⟨M, ‹_›⟩]
    exact M'.property
  let eUnit : (Scheme.Modules.pullback g).obj (𝟙_ T.Modules) ≅ 𝟙_ T'.Modules :=
    Scheme.Modules.pullbackObjUnitIso g
  let φ' : 𝟙_ T'.Modules ⟶ (Scheme.Modules.pullback g).obj M :=
    eUnit.inv ≫ (Scheme.Modules.pullback g).map φ
  have hiso_iff : IsIso ((Scheme.Modules.pullback g).map φ) ↔ IsIso φ' := by
    constructor
    · intro _; exact inferInstance
    · intro _; exact IsIso.of_isIso_comp_left eUnit.inv _
  rw [hiso_iff, unitHom_isIso_iff_nonvanishingLocus_eq_top]
  have hsec : AlgebraicGeometry.Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback g).obj M) φ' =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app ⊤
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M φ) := by
    have hadj := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.naturality φ
    have happ := congrArg (fun α => α.app ⊤ (1 : Γ(T, ⊤))) hadj
    erw [Scheme.Modules.unitHomEquivTop_apply, Scheme.Modules.unitHomEquivTop_apply]
    change ((Scheme.Modules.pullback g).map φ).app ⊤ (eUnit.inv.app ⊤ (1 : Γ(T', ⊤))) = _
    have hunit1 : eUnit.inv.app ⊤ (1 : Γ(T', ⊤)) =
        ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (𝟙_ T.Modules)).app ⊤
          (1 : Γ(T, ⊤)) :=
      (Scheme.Hom.pullbackObjUnitIso_inv_app_one (g := g)).trans
        (Scheme.Hom.pullbackSections_apply g (𝟙_ T.Modules) ⊤ (1 : Γ(T, ⊤)))
    rw [hunit1]
    exact happ.symm
  rw [hsec]
  have hloc : Scheme.Modules.nonvanishingLocus ((Scheme.Modules.pullback g).obj M)
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app ⊤
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M φ)) =
      g ⁻¹ᵁ Scheme.Modules.nonvanishingLocus M (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M φ) :=
    le_antisymm
      (HodgeAtoms.nonvanishingLocus_pullback_unit_le g M (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M φ))
      (HodgeAtoms.le_nonvanishingLocus_pullback_unit g M (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M φ))
  erw [hloc]
  constructor
  · intro h
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ (⊤ : T'.Opens) := trivial
    rw [← h] at hx
    exact hx
  · intro h
    ext x
    exact ⟨fun _ => trivial, fun _ => h ⟨x, rfl⟩⟩

/-- For any morphism `a : L ⟶ 𝒪_T` from an invertible sheaf `L` to the trivial rank-one sheaf on a
scheme `T`, there exists an open subset `W ⊆ T` such that for every scheme morphism `g : T' ⟶ T`,
the pullback `g^* a` is an isomorphism if and only if `Set.range g ⊆ W`. -/
theorem invertibleSheaf_hom_to_trivial_isoLocus {T : Scheme.{u}} (L : InvertibleSheaf T)
    (a : L.obj ⟶ ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T)).obj) :
    ∃ W : T.Opens, ∀ {T' : Scheme.{u}} (g : T' ⟶ T),
      IsIso ((Scheme.Modules.pullback g).map a) ↔ Set.range g ⊆ (W : Set T) := by
  let L_flf : FiniteLocallyFreeSheaf T := (InvertibleSheaf.toFiniteLocallyFree T).obj L
  let O_flf : FiniteLocallyFreeSheaf T :=
    (InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T)
  let a_flf : L_flf ⟶ O_flf := ObjectProperty.homMk a
  let eUnitDual : 𝟙_ T.Modules ≅ (ihom (𝟙_ T.Modules)).obj (𝟙_ T.Modules) :=
    { hom := MonoidalClosed.curry (λ_ (𝟙_ T.Modules)).hom
      inv := (λ_ ((ihom (𝟙_ T.Modules)).obj (𝟙_ T.Modules))).inv ≫
        (ihom.ev (𝟙_ T.Modules)).app (𝟙_ T.Modules)
      hom_inv_id := by
        rw [← Category.assoc]
        have h1 : MonoidalClosed.curry (λ_ (𝟙_ T.Modules)).hom ≫
            (λ_ ((ihom (𝟙_ T.Modules)).obj (𝟙_ T.Modules))).inv =
            (λ_ (𝟙_ T.Modules)).inv ≫ (𝟙_ T.Modules ◁ MonoidalClosed.curry (λ_ (𝟙_ T.Modules)).hom) := by
          simp
        rw [h1, Category.assoc]
        change (λ_ (𝟙_ T.Modules)).inv ≫ MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ (𝟙_ T.Modules)).hom) = _
        rw [MonoidalClosed.uncurry_curry]
        simp
      inv_hom_id := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_id_eq_ev, MonoidalClosed.uncurry_eq,
          MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
          Category.assoc, Category.assoc]
        change (𝟙_ T.Modules ◁ (λ_ _).inv) ≫ (𝟙_ T.Modules ◁ (ihom.ev (𝟙_ T.Modules)).app (𝟙_ T.Modules)) ≫
            MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ (𝟙_ T.Modules)).hom) = _
        rw [MonoidalClosed.uncurry_curry]
        have hnat : (𝟙_ T.Modules ◁ (ihom.ev (𝟙_ T.Modules)).app (𝟙_ T.Modules)) ≫ (λ_ (𝟙_ T.Modules)).hom =
            (λ_ (𝟙_ T.Modules ⊗ (ihom (𝟙_ T.Modules)).obj (𝟙_ T.Modules))).hom ≫
              (ihom.ev (𝟙_ T.Modules)).app (𝟙_ T.Modules) :=
          MonoidalCategory.leftUnitor_naturality ((ihom.ev (𝟙_ T.Modules)).app (𝟙_ T.Modules))
        rw [hnat, ← Category.assoc]
        have htri : (𝟙_ T.Modules ◁ (λ_ ((ihom (𝟙_ T.Modules)).obj (𝟙_ T.Modules))).inv) ≫
            (λ_ (𝟙_ T.Modules ⊗ (ihom (𝟙_ T.Modules)).obj (𝟙_ T.Modules))).hom =
            𝟙 (𝟙_ T.Modules ⊗ (ihom (𝟙_ T.Modules)).obj (𝟙_ T.Modules)) := by
          simp
        rw [htri, Category.id_comp] }
  let ePre : (ihom (𝟙_ T.Modules)).obj (𝟙_ T.Modules) ≅ O_flf.dual.obj :=
    { hom := (MonoidalClosed.pre (InvertibleSheaf.trivialObjIsoUnit T).hom).app (𝟙_ T.Modules)
      inv := (MonoidalClosed.pre (InvertibleSheaf.trivialObjIsoUnit T).inv).app (𝟙_ T.Modules)
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id]
        rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id, MonoidalClosed.pre_id]
        rfl }
  let eODual : 𝟙_ T.Modules ≅ O_flf.dual.obj := eUnitDual ≪≫ ePre
  have hLdual_inv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T L_flf.dual.obj := by
    have hEq : L_flf.dual.obj = L.dual.obj := by
      rw [FiniteLocallyFreeSheaf.dual_obj, InvertibleSheaf.dual_obj]
      rfl
    rw [hEq]
    exact L.dual.property
  let aDual : O_flf.dual ⟶ L_flf.dual :=
    FiniteLocallyFreeSheaf.dualFunctor.map (X := op O_flf) (Y := op L_flf) (Quiver.Hom.op a_flf)
  let φ : 𝟙_ T.Modules ⟶ L_flf.dual.obj := eODual.hom ≫ aDual.hom
  refine ⟨Scheme.Modules.nonvanishingLocus L_flf.dual.obj (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop L_flf.dual.obj φ),
    fun {T'} g => ?_⟩
  rw [← unitHom_pullback_isIso_iff_range_subset g L_flf.dual.obj φ]
  have h1 : IsIso ((Scheme.Modules.pullback g).map φ) ↔
      IsIso ((Scheme.Modules.pullback g).map aDual.hom) := by
    change IsIso ((Scheme.Modules.pullback g).map (eODual.hom ≫ aDual.hom)) ↔ _
    rw [(Scheme.Modules.pullback g).map_comp]
    constructor
    · intro h
      have : IsIso ((Scheme.Modules.pullback g).map eODual.hom ≫
          (Scheme.Modules.pullback g).map aDual.hom) := h
      exact IsIso.of_isIso_comp_left ((Scheme.Modules.pullback g).map eODual.hom) _
    · intro h
      have : IsIso ((Scheme.Modules.pullback g).map aDual.hom) := h
      exact inferInstance
  have h2 : IsIso ((Scheme.Modules.pullback g).map aDual.hom) ↔
      IsIso ((FiniteLocallyFreeSheaf.pullback g).map aDual) := by
    have hmap : ((FiniteLocallyFreeSheaf.pullback g).map aDual).hom =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g O_flf.dual) ≫
          (Scheme.Modules.pullback g).map aDual.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g L_flf.dual).symm :=
      FiniteLocallyFreeSheaf.pullback_map_hom g aDual
    constructor
    · intro h
      have : IsIso ((Scheme.Modules.pullback g).map aDual.hom) := h
      have : IsIso ((Scheme.Modules.isFiniteLocallyFree T').ι.map
          ((FiniteLocallyFreeSheaf.pullback g).map aDual)) := by
        change IsIso ((FiniteLocallyFreeSheaf.pullback g).map aDual).hom
        rw [hmap]
        infer_instance
      exact (Scheme.Modules.isFiniteLocallyFree T').fullyFaithfulι.isIso_of_isIso_map _
    · intro h
      have : IsIso ((FiniteLocallyFreeSheaf.pullback g).map aDual) := h
      have hhom : IsIso ((FiniteLocallyFreeSheaf.pullback g).map aDual).hom :=
        Functor.map_isIso (Scheme.Modules.isFiniteLocallyFree T').ι _
      rw [hmap] at hhom
      have : IsIso (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g O_flf.dual) ≫
          (Scheme.Modules.pullback g).map aDual.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g L_flf.dual).symm) := hhom
      have : IsIso ((Scheme.Modules.pullback g).map aDual.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g L_flf.dual).symm) :=
        IsIso.of_isIso_comp_left (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g O_flf.dual)) _
      exact IsIso.of_isIso_comp_right _ (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g L_flf.dual).symm)
  have h3 : IsIso ((FiniteLocallyFreeSheaf.pullback g).map aDual) ↔
      IsIso (FiniteLocallyFreeSheaf.dualFunctor.map (Quiver.Hom.op ((FiniteLocallyFreeSheaf.pullback g).map a_flf))) := by
    have hnat : (FiniteLocallyFreeSheaf.pullback g).map aDual ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso g L_flf).hom =
        (FiniteLocallyFreeSheaf.pullbackDualIso g O_flf).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (Quiver.Hom.op ((FiniteLocallyFreeSheaf.pullback g).map a_flf)) :=
      FiniteLocallyFreeSheaf.pullbackDualIso_naturality g a_flf
    constructor
    · intro h
      have : IsIso ((FiniteLocallyFreeSheaf.pullbackDualIso g O_flf).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (Quiver.Hom.op ((FiniteLocallyFreeSheaf.pullback g).map a_flf))) := by
        rw [← hnat]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ h (Iso.isIso_hom _)
      exact IsIso.of_isIso_comp_left (FiniteLocallyFreeSheaf.pullbackDualIso g O_flf).hom _
    · intro h
      have : IsIso ((FiniteLocallyFreeSheaf.pullback g).map aDual ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso g L_flf).hom) := by
        rw [hnat]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) h
      exact IsIso.of_isIso_comp_right _ (FiniteLocallyFreeSheaf.pullbackDualIso g L_flf).hom
  have h4 : IsIso (FiniteLocallyFreeSheaf.dualFunctor.map (Quiver.Hom.op ((FiniteLocallyFreeSheaf.pullback g).map a_flf))) ↔
      IsIso ((FiniteLocallyFreeSheaf.pullback g).map a_flf) := by
    constructor
    · intro h
      have : IsIso (FiniteLocallyFreeSheaf.dualFunctor.map (Quiver.Hom.op ((FiniteLocallyFreeSheaf.pullback g).map a_flf))) := h
      have hdd : IsIso (FiniteLocallyFreeSheaf.dualFunctor.map
          (Quiver.Hom.op (FiniteLocallyFreeSheaf.dualFunctor.map
            (Quiver.Hom.op ((FiniteLocallyFreeSheaf.pullback g).map a_flf))))) :=
        Functor.map_isIso FiniteLocallyFreeSheaf.dualFunctor _
      have heval := FiniteLocallyFreeSheaf.evalIso_naturality ((FiniteLocallyFreeSheaf.pullback g).map a_flf)
      have : IsIso (((FiniteLocallyFreeSheaf.pullback g).map a_flf) ≫
          (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback g).obj O_flf)).hom) := by
        rw [heval]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) hdd
      exact IsIso.of_isIso_comp_right _ (FiniteLocallyFreeSheaf.evalIso _).hom
    · intro h
      have : IsIso ((FiniteLocallyFreeSheaf.pullback g).map a_flf) := h
      have : IsIso (Quiver.Hom.op ((FiniteLocallyFreeSheaf.pullback g).map a_flf)) := inferInstance
      exact inferInstance
  have h5 : IsIso ((FiniteLocallyFreeSheaf.pullback g).map a_flf) ↔
      IsIso ((Scheme.Modules.pullback g).map a) := by
    have hmap : ((FiniteLocallyFreeSheaf.pullback g).map a_flf).hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g L_flf) ≫
        (Scheme.Modules.pullback g).map a ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g O_flf).symm :=
      FiniteLocallyFreeSheaf.pullback_map_hom g a_flf
    constructor
    · intro h
      have : IsIso ((FiniteLocallyFreeSheaf.pullback g).map a_flf) := h
      have hhom : IsIso ((FiniteLocallyFreeSheaf.pullback g).map a_flf).hom :=
        Functor.map_isIso (Scheme.Modules.isFiniteLocallyFree T').ι _
      rw [hmap] at hhom
      have : IsIso (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g L_flf) ≫
          (Scheme.Modules.pullback g).map a ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g O_flf).symm) := hhom
      have : IsIso ((Scheme.Modules.pullback g).map a ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g O_flf).symm) :=
        IsIso.of_isIso_comp_left (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g L_flf)) _
      exact IsIso.of_isIso_comp_right _ (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g O_flf).symm)
    · intro h
      have : IsIso ((Scheme.Modules.pullback g).map a) := h
      have : IsIso ((Scheme.Modules.isFiniteLocallyFree T').ι.map
          ((FiniteLocallyFreeSheaf.pullback g).map a_flf)) := by
        change IsIso ((FiniteLocallyFreeSheaf.pullback g).map a_flf).hom
        rw [hmap]
        infer_instance
      exact (Scheme.Modules.isFiniteLocallyFree T').fullyFaithfulι.isIso_of_isIso_map _
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).symm

end HodgeAtoms.Stack
