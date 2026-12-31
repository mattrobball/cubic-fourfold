module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Biproduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.sheaf_of_modules.sections_is_sheaf.finite_locally_free_morphism_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme_public.sectionsMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme_public.symPresheaf

/-!
# The vector group scheme `V(F)` of a finite locally free module

`V(F) = Spec_X Sym(F^∨)` is Tau Ceti's geometric total space `totalSpaceScheme X`; `V(u)` is
`Spec Sym(u^∨)`, its map; `𝕍(F)` is the presheaf `(g : T' → T) ↦
Γ(T', g^*F)` on `Sch/T`, with `Γ(T', g^*F)` written `Hom(g^*𝒪_T, g^*F)` so that its
restriction maps are Mathlib's `Pseudofunctor.presheafHom` for the pullback pseudofunctor.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry Scheme.AffineZariskiSite
open TauCeti.AlgebraicGeometry (totalSpaceScheme)
open scoped TensorProduct

universe u

namespace HodgeAtoms.VectorGroupScheme

variable {X : Scheme.{0}}

/-- The dual `F^∨ = Hom(F, 𝒪_X)` of an `𝒪_X`-module (internal hom into the unit). -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.dual_module"]
def dual (F : X.Modules) : X.Modules := (ihom F).obj (𝟙_ X.Modules)




/-- `Sym ψ : Sym N ⟶ Sym M` for a morphism of `𝒪_X`-modules `ψ : N ⟶ M`: on each open `U` it is
Tau Ceti's `SymmetricAlgebra.map` of the `Γ(X, U)`-linear map `ψ_U`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.sym_map"]
def symMap {N M : X.Modules} (ψ : N ⟶ M) : symPresheaf N ⟶ symPresheaf M where
  app U := CommRingCat.ofHom (SymmetricAlgebra.map Γ(X, U.unop)
    ({ toFun := fun m => ψ.app U.unop m
       map_add' := fun a b => map_add _ a b
       map_smul' := fun r m => Scheme.Modules.Hom.app_smul ψ r m } :
      Γ(N, U.unop) →ₗ[Γ(X, U.unop)] Γ(M, U.unop))).toRingHom
  naturality {U V} i := by
    obtain ⟨U⟩ := U
    obtain ⟨V⟩ := V
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    change SymmetricAlgebra.map Γ(X, V)
        ({ toFun := fun m => ψ.app V m
           map_add' := fun a b => map_add _ a b
           map_smul' := fun r m => Scheme.Modules.Hom.app_smul ψ r m } :
          Γ(N, V) →ₗ[Γ(X, V)] Γ(M, V)) (symRestrict N i.unop.le x) =
      symRestrict M i.unop.le (SymmetricAlgebra.map Γ(X, U)
        ({ toFun := fun m => ψ.app U m
           map_add' := fun a b => map_add _ a b
           map_smul' := fun r m => Scheme.Modules.Hom.app_smul ψ r m } :
          Γ(N, U) →ₗ[Γ(X, U)] Γ(M, U)) x)
    have restrict_scalar (P : X.Modules) {U V : X.Opens} (h : V ≤ U) (s : Γ(X, U)) :
        symRestrict P h (algebraMap Γ(X, U) (SymmetricAlgebra Γ(X, U) Γ(P, U)) s) =
          algebraMap Γ(X, V) (SymmetricAlgebra Γ(X, V) Γ(P, V))
            (X.presheaf.map (homOfLE h).op s) := by
      simp [symRestrict]
      rfl
    induction x using SymmetricAlgebra.induction with
    | algebraMap r => simp [restrict_scalar]
    | ι m =>
      simp [symRestrict]
      exact congr_arg _ (ConcreteCategory.congr_hom
        (ψ.mapPresheaf.naturality (homOfLE i.unop.le).op) m)
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]

/-- The dual `F^∨` of a finite locally free `𝒪_X`-module `F` is finite locally free. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.dual_finite_locally_free"]
theorem dual_isFiniteLocallyFree (F : X.Modules)
    (hF : Scheme.Modules.isFiniteLocallyFree X F) :
    Scheme.Modules.isFiniteLocallyFree X (SheafOfModules.dual F) := by
  have hfree : SheafOfModules.IsLocallyFree F := hF.1
  have hpres : SheafOfModules.IsFinitePresentation F := hF.2
  have : SheafOfModules.IsFiniteType F :=
    @SheafOfModules.instIsFiniteTypeOfIsFinitePresentation _ _ _ _ _ _ F hpres
  exact SheafOfModules.isFiniteLocallyFree_ihom_unit (R := X.sheaf) F

/-- `V(F) = Spec_X Sym(F^∨) → X` for a finite locally free `𝒪_X`-module `F` on any scheme `X`:
Tau Ceti's geometric total space `totalSpaceScheme X`, the relative spectrum of the
quasi-coherent symmetric algebra of the dual `F^∨`, as a scheme over `X`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme"]
def vectorGroupScheme {X : Scheme.{u}} (F : X.Modules)
    (hF : Scheme.Modules.isFiniteLocallyFree _ F) : Over X :=
  (MorphismProperty.Over.forget _ _ X).obj
    ((TauCeti.AlgebraicGeometry.totalSpaceScheme X).obj ⟨F, hF⟩)



-- Retired node (ledger RETIRE onto GrothendieckTopology.over (Scheme.fppfTopology.over (Spec ℂ)) T; user "No delete. Retire.", Nov 11 2026): kept, unused.
/-- The big fppf site `T_fl = (Sch_ℂ/T)_fppf` of a `ℂ`-scheme `T`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.big_fppf_site"]
abbrev bigFppfTopology (T : Over (Spec (CommRingCat.of ℂ))) : GrothendieckTopology (Over T) :=
  (Scheme.fppfTopology.over (Spec (CommRingCat.of ℂ))).over T

/-- The structure presheaf `𝒪_{T_fl}(g : T' → T) = Γ(T', 𝒪_{T'})` on `Sch_ℂ/T`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.structure_ring"]
def structureRing (T : Over (Spec (CommRingCat.of ℂ))) : (Over T)ᵒᵖ ⥤ CommRingCat :=
  (Over.forget T ⋙ Over.forget _).op ⋙ Scheme.Γ

/-- `V(F) → T` is affine and smooth, and Zariski-locally on `T` it is `𝔸^r` over the base. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.affine_smooth_local_model"]
theorem vectorGroupScheme_affine_smooth {T : Over (Spec (CommRingCat.of ℂ))}
    (F : T.left.Modules) (hF : Scheme.Modules.isFiniteLocallyFree _ F) :
    IsAffineHom ((totalSpaceScheme T.left).obj ⟨F, hF⟩).hom ∧ Smooth ((totalSpaceScheme T.left).obj ⟨F, hF⟩).hom ∧
      ∀ x : T.left, ∃ (U : T.left.Opens) (_ : x ∈ U) (r : ℕ)
        (e : pullback ((totalSpaceScheme T.left).obj ⟨F, hF⟩).hom U.ι ≅ 𝔸(Fin r; U)),
          e.hom ≫ 𝔸(Fin r; U) ↘ U = pullback.snd _ _ := by
  let X : Scheme := T.left
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X := ⟨F, hF⟩
  have key : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (r : ℕ)
      (e : pullback ((totalSpaceScheme T.left).obj ⟨F, hF⟩).hom U.ι ≅ 𝔸(Fin r; U)),
        e.hom ≫ 𝔸(Fin r; U) ↘ U = pullback.snd _ _ := by
    intro x
    obtain ⟨q, hq, hq'⟩ :=
      (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType F).mp hF
    obtain ⟨i, hi⟩ : ∃ i, x ∈ q.X i := TopologicalSpace.Opens.mem_iSup.mp
      (((Opens.coversTop_iff (U := q.X)).mp q.coversTop).symm ▸ TopologicalSpace.Opens.mem_top x :
        x ∈ ⨆ i, q.X i)
    let U : X.Opens := q.X i
    have := hq.isIso i
    let I := (q.generators i).I
    have : Finite I := (hq'.isFiniteType i).finite
    let eM : (Scheme.Modules.pullback U.ι).obj F ≅ SheafOfModules.free I :=
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app F).symm ≪≫
        Scheme.Modules.restrictIsoFreeOfOverIsoFree F U (asIso (q.generators i).π).symm
    let eE : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback U.ι).obj E ≅
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free U I :=
      ObjectProperty.isoMk _
        (eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj U.ι E) ≪≫ eM ≪≫
          eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free_obj U I).symm)
    let e₁ : (TauCeti.AlgebraicGeometry.baseChangeAffineSchemeOver U.ι).obj
        ((TauCeti.AlgebraicGeometry.totalSpaceScheme X).obj E) ≅
          TauCeti.AlgebraicGeometry.affineSpaceOver U I :=
      ((TauCeti.AlgebraicGeometry.totalSpaceSchemeBaseChangeIso U.ι).app E).symm ≪≫
        (TauCeti.AlgebraicGeometry.totalSpaceScheme U).mapIso eE ≪≫
        TauCeti.AlgebraicGeometry.totalSpaceFreeIso U I
    let σ : I ≃ Fin (Nat.card I) := Finite.equivFin I
    let e₂ : 𝔸(I; U) ≅ 𝔸(Fin (Nat.card I); U) :=
      ⟨AffineSpace.reindex σ.symm U, AffineSpace.reindex σ U,
        (AffineSpace.reindex_comp (↾σ) (↾σ.symm) U).symm.trans (by
          convert AffineSpace.reindex_id (n := I) (S := U)
          ext a; exact σ.symm_apply_apply a),
        (AffineSpace.reindex_comp (↾σ.symm) (↾σ) U).symm.trans (by
          convert AffineSpace.reindex_id (n := Fin (Nat.card I)) (S := U)
          ext a; simp)⟩
    refine ⟨U, hi, Nat.card I, (Over.forget _).mapIso
      ((MorphismProperty.Over.forget _ _ _).mapIso e₁) ≪≫ e₂, ?_⟩
    have hw := MorphismProperty.Over.w e₁.hom
    change (e₁.hom.left ≫ AffineSpace.reindex σ.symm U) ≫ _ = _
    exact (Category.assoc _ _ _).trans
      ((congrArg (e₁.hom.left ≫ ·) (AffineSpace.reindex_over _ _)).trans hw)
  choose U hxU r e he using key
  refine ⟨((TauCeti.AlgebraicGeometry.totalSpaceScheme X).obj E).prop, ?_,
    fun x => ⟨U x, hxU x, r x, e x, he x⟩⟩
  have hLocal : ∀ x : T.left, Smooth (pullback.snd ((totalSpaceScheme T.left).obj ⟨F, hF⟩).hom (U x).ι) := by
    intro x
    rw [← he x]
    infer_instance
  set_option backward.isDefEq.respectTransparency false in
    exact (IsZariskiLocalAtTarget.iff_of_openCover (P := @Smooth)
      (T.left.openCoverOfIsOpenCover U
        (eq_top_iff.mpr fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩))).mpr hLocal

open ZeroObject in
/-- Witness of non-vacuity: `V(𝒪_T^r) = 𝔸^r_T` over `T`, and `V(0) = T`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.free_and_zero_examples"]
theorem vectorGroupScheme_free_zero {T : Over (Spec (CommRingCat.of ℂ))} (r : ℕ) :
    (∃ (h : Scheme.Modules.isFiniteLocallyFree _ (SheafOfModules.free (R := T.left.ringCatSheaf) (Fin r) :
        T.left.Modules)) (e : ((totalSpaceScheme T.left).obj ⟨_, h⟩).left ≅ 𝔸(Fin r; T.left)),
        e.hom ≫ 𝔸(Fin r; T.left) ↘ T.left = ((totalSpaceScheme T.left).obj ⟨_, h⟩).hom) ∧
      ∃ h : Scheme.Modules.isFiniteLocallyFree _ (0 : T.left.Modules), IsIso ((totalSpaceScheme T.left).obj ⟨0, h⟩).hom := by
  let X : Scheme := T.left
  refine ⟨⟨(TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free X (Fin r)).property,
    (Over.forget _).mapIso ((MorphismProperty.Over.forget _ _ _).mapIso
      (TauCeti.AlgebraicGeometry.totalSpaceFreeIso X (Fin r))),
    MorphismProperty.Over.w (TauCeti.AlgebraicGeometry.totalSpaceFreeIso X (Fin r)).hom⟩, ?_⟩
  have hzero : Scheme.Modules.isFiniteLocallyFree X (0 : X.Modules) :=
    ObjectProperty.prop_zero (Scheme.Modules.isFiniteLocallyFree X)
  let z : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free X (Fin 0)) ≅
      (⟨0, hzero⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X) :=
    ObjectProperty.isoMk _
      (TauCeti.SheafOfModules.isZero_free (S := X.ringCatSheaf) (Fin 0)).isoZero
  let e : (TauCeti.AlgebraicGeometry.totalSpaceScheme X).obj ⟨0, hzero⟩ ≅
      TauCeti.AlgebraicGeometry.affineSpaceOver X (Fin 0) :=
    (TauCeti.AlgebraicGeometry.totalSpaceScheme X).mapIso z.symm ≪≫
      TauCeti.AlgebraicGeometry.totalSpaceFreeIso X (Fin 0)
  refine ⟨hzero, ?_⟩
  let e' := (Over.forget _).mapIso ((MorphismProperty.Over.forget _ _ _).mapIso e)
  have hw : e'.hom ≫ 𝔸(Fin 0; X) ↘ X = ((totalSpaceScheme X).obj ⟨0, hzero⟩).hom :=
    MorphismProperty.Over.w e.hom
  rw [← hw]
  have : IsIso (𝔸(Fin 0; X) ↘ X) := inferInstance
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom e') this

/-! The point description is split into the identification of the two section presheaves and the
finite locally free duality that turns sections into functionals. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.functor_of_points.sections_compatibility"]
private theorem vectorGroupScheme_sectionsPresheafIso {X : Scheme.{0}} (F : X.Modules)
    (hF : Scheme.Modules.isFiniteLocallyFree X F) :
    Nonempty (sections F ≅ (TauCeti.AlgebraicGeometry.pullbackSectionsPresheaf X).obj
      ⟨F, hF⟩) := by
  refine ⟨NatIso.ofComponents (fun T ↦
    (Scheme.Modules.pullbackObjUnitIso T.unop.hom).homFromEquiv.toIso) ?_⟩
  intro T T' g
  refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  change (Scheme.Modules.pullbackObjUnitIso T'.unop.hom).inv ≫
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F :=
      Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) (M₁ := 𝟙_ X.Modules) (M₂ := F)
      (f₁ := T.unop.hom) (f₂ := T.unop.hom) s g.unop.left T'.unop.hom T'.unop.hom
      (Over.w g.unop) (Over.w g.unop) =
    ((TauCeti.AlgebraicGeometry.pullbackSectionsPresheaf X).obj ⟨F, hF⟩).map g
      ((Scheme.Modules.pullbackObjUnitIso T.unop.hom).inv ≫ s)
  rw [TauCeti.AlgebraicGeometry.pullbackSectionsPresheaf_obj_map_apply]
  have naturality {Y Z : Scheme} (f : Z ⟶ Y) (q : Y ⟶ X) (r : Z ⟶ X) (w : f ≫ q = r)
      (s : (Scheme.Modules.pullback q).obj (𝟙_ X.Modules) ⟶ (Scheme.Modules.pullback q).obj F) :
      (Scheme.Modules.pullbackObjUnitIso r).inv ≫ Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          (F := Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) (M₁ := 𝟙_ X.Modules)
          (M₂ := F) (f₁ := q) (f₂ := q) s f r r w w =
        (Scheme.Modules.pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map
          ((Scheme.Modules.pullbackObjUnitIso q).inv ≫ s) ≫
            (Scheme.Modules.pullbackComp f q).hom.app F ≫ (Scheme.Modules.pullbackCongr w).hom.app F := by
    subst r
    simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, op_comp, Quiver.Hom.comp_toLoc,
      Pseudofunctor.mapComp'_eq_mapComp, Scheme.Modules.pullbackCongr, eqToIso_refl,
      Iso.refl_hom, NatTrans.id_app, Category.comp_id]
    change (Scheme.Modules.pullbackObjUnitIso (f ≫ q)).inv ≫
        (((Scheme.Modules.pullbackComp f q).inv.app _ ≫ 𝟙 _) ≫ (Scheme.Modules.pullback f).map s ≫
          (𝟙 _ ≫ (Scheme.Modules.pullbackComp f q).hom.app F)) = _
    rw [← Scheme.Modules.pullbackObjUnitIso_inv_comp f q]
    simp only [Category.comp_id, Category.id_comp, Functor.map_comp, Category.assoc,
      Iso.hom_inv_id_app_assoc]
  exact naturality _ _ _ (Over.w g.unop) s

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.functor_of_points.dual_functionals"]
private theorem vectorGroupScheme_sectionsDualIso {X : Scheme.{0}} (F : X.Modules)
    (hF : Scheme.Modules.isFiniteLocallyFree X F) :
    Nonempty (sections F ≅ (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁).presheafHom
      (S := X) (SheafOfModules.dual F) (𝟙_ X.Modules)) := by
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X := ⟨F, hF⟩
  let Q := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent X).obj
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E)
  obtain ⟨i⟩ := vectorGroupScheme_sectionsPresheafIso F hF
  refine ⟨i ≪≫ ((TauCeti.AlgebraicGeometry.totalSpaceHomIso X).app E).symm ≪≫ ?_⟩
  change yoneda.obj ((MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) ≅ _
  rw [TauCeti.AlgebraicGeometry.totalSpaceScheme_obj]
  have hQ : Q.obj = SheafOfModules.dual F := by
    rw [show Q.obj = _ from TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent_obj_obj _ _,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual_obj]
    rfl
  rw [← hQ]
  refine NatIso.ofComponents (fun T ↦
    ((TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraPullbackHomEquiv Q T.unop).trans
      (Scheme.Modules.pullbackObjUnitIso T.unop.hom).symm.homToEquiv).toIso) ?_
  intro T T' g
  refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
  change TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraPullbackHomEquiv Q T'.unop
    (g.unop ≫ t) ≫ (Scheme.Modules.pullbackObjUnitIso T'.unop.hom).inv =
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F :=
      Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) (M₁ := Q.obj) (M₂ := 𝟙_ X.Modules)
      (f₁ := T.unop.hom) (f₂ := T.unop.hom)
      (TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraPullbackHomEquiv Q T.unop t ≫
        (Scheme.Modules.pullbackObjUnitIso T.unop.hom).inv) g.unop.left T'.unop.hom T'.unop.hom
      (Over.w g.unop) (Over.w g.unop)
  rw [TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraPullbackHomEquiv_comp]
  have naturality {Y Z : Scheme} (f : Z ⟶ Y) (q : Y ⟶ X) (r : Z ⟶ X) (w : f ≫ q = r)
      (M : X.Modules) (φ : (Scheme.Modules.pullback q).obj M ⟶ 𝟙_ Y.Modules) :
      ((Scheme.Modules.pullbackCongr w).inv.app M ≫ (Scheme.Modules.pullbackComp f q).inv.app M ≫
          (Scheme.Modules.pullback f).map φ ≫ (Scheme.Modules.pullbackObjUnitIso f).hom) ≫
          (Scheme.Modules.pullbackObjUnitIso r).inv =
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          (F := Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) (M₁ := M)
          (M₂ := 𝟙_ X.Modules) (f₁ := q) (f₂ := q)
          (φ ≫ (Scheme.Modules.pullbackObjUnitIso q).inv) f r r w w := by
    subst r
    simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, op_comp, Quiver.Hom.comp_toLoc,
      Pseudofunctor.mapComp'_eq_mapComp, Scheme.Modules.pullbackCongr, eqToIso_refl,
      Iso.refl_inv, NatTrans.id_app, Category.id_comp]
    change _ = ((Scheme.Modules.pullbackComp f q).inv.app M ≫ 𝟙 _) ≫
      (Scheme.Modules.pullback f).map (φ ≫ (Scheme.Modules.pullbackObjUnitIso q).inv) ≫
        (𝟙 _ ≫ (Scheme.Modules.pullbackComp f q).hom.app _)
    rw [← Scheme.Modules.pullbackObjUnitIso_inv_comp f q]
    simp only [Category.comp_id, Category.id_comp, Functor.map_comp, Category.assoc,
      Iso.hom_inv_id_assoc]
  exact naturality _ _ _ (Over.w g.unop) Q.obj
    (TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraPullbackHomEquiv Q T.unop t)

/-- (a) `V(F)` represents `(g : T' → T) ↦ Γ(T', g^*F)`, naturally in `T'`, and this functor is
`Hom(g^*F^∨, g^*𝒪_T)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.functor_of_points"]
theorem vectorGroupScheme_represents {T : Over (Spec (CommRingCat.of ℂ))}
    (F : T.left.Modules) (hF : Scheme.Modules.isFiniteLocallyFree _ F) :
    Nonempty (yoneda.obj ((MorphismProperty.Over.forget _ _ T.left).obj
      ((totalSpaceScheme T.left).obj ⟨F, hF⟩)) ≅ sections F) ∧
      Nonempty (sections F ≅ (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁).presheafHom
        (S := T.left) (SheafOfModules.dual F) (𝟙_ T.left.Modules)) := by
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf T.left := ⟨F, hF⟩
  obtain ⟨hSections⟩ := vectorGroupScheme_sectionsPresheafIso F hF
  have hDual := vectorGroupScheme_sectionsDualIso F hF
  have hRep :
      yoneda.obj ((MorphismProperty.Over.forget _ _ T.left).obj
        ((totalSpaceScheme T.left).obj E)) ≅ sections F :=
    (TauCeti.AlgebraicGeometry.totalSpaceHomIso T.left).app E ≪≫ hSections.symm
  exact ⟨⟨hRep⟩, hDual⟩

open MonObj

/-- Turn an additive group object in a cartesian monoidal category into the multiplicative
group object with the same underlying data. -/
private def grpObjOfAddGrpObj {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (M : C) [AddGrpObj M] : GrpObj M where
  one := AddMonObj.zero
  mul := AddMonObj.add
  one_mul := AddMonObj.zero_add M
  mul_one := AddMonObj.add_zero M
  mul_assoc := AddMonObj.add_assoc M
  inv := AddGrpObj.neg
  left_inv := AddGrpObj.left_neg M
  right_inv := AddGrpObj.right_neg M

/-- Multiplication in the multiplicative group object from an additive group object is the
pairing followed by addition. -/
private lemma grpObjOfAddGrpObj_mul_hom {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {M T' : C} [AddGrpObj M] (a b : T' ⟶ M) :
    letI := grpObjOfAddGrpObj M
    a * b = CartesianMonoidalCategory.lift a b ≫ AddMonObj.add := by
  letI := grpObjOfAddGrpObj M
  exact CategoryTheory.Hom.mul_def a b

/-- A commutative additive group object becomes a commutative multiplicative group object. -/
private lemma isCommMonObj_grpObjOfAddGrpObj {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [BraidedCategory C] (M : C) [AddGrpObj M]
    [IsCommAddMonObj M] :
    letI := grpObjOfAddGrpObj M
    IsCommMonObj M :=
  letI := grpObjOfAddGrpObj M
  ⟨CategoryTheory.IsCommAddMonObj.add_comm M⟩

/-- A homomorphism of additive group objects is a homomorphism of multiplicative group objects
with the bridged structures. -/
private lemma isMonHom_grpObjOfAddGrpObj {C : Type*} [Category C]
    [CartesianMonoidalCategory C] {M N : C} [AddGrpObj M] [AddGrpObj N]
    (f : M ⟶ N) [IsAddMonHom f] :
    letI := grpObjOfAddGrpObj M
    letI := grpObjOfAddGrpObj N
    IsMonHom f :=
  letI := grpObjOfAddGrpObj M
  letI := grpObjOfAddGrpObj N
  ⟨CategoryTheory.IsAddMonHom.zero_hom f, CategoryTheory.IsAddMonHom.add_hom f⟩

/-- The section presheaf identification with an explicit inverse formula. -/
private theorem sectionsPresheafIso_exists {X : Scheme.{0}} (F : X.Modules)
    (hF : Scheme.Modules.isFiniteLocallyFree X F) :
    ∃ i : sections F ≅ (TauCeti.AlgebraicGeometry.pullbackSectionsPresheaf X).obj ⟨F, hF⟩,
      ∀ (S : (Over X)ᵒᵖ)
        (s : 𝟙_ S.unop.left.Modules ⟶ (Scheme.Modules.pullback S.unop.hom).obj F),
        i.inv.app S s = (Scheme.Modules.pullbackObjUnitIso S.unop.hom).hom ≫ s := by
  refine ⟨NatIso.ofComponents (fun S ↦
    (Scheme.Modules.pullbackObjUnitIso S.unop.hom).homFromEquiv.toIso) ?_,
    fun S s => rfl⟩
  intro S S' g
  refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  change (Scheme.Modules.pullbackObjUnitIso S'.unop.hom).inv ≫
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F :=
      Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) (M₁ := 𝟙_ X.Modules) (M₂ := F)
      (f₁ := S.unop.hom) (f₂ := S.unop.hom) s g.unop.left S'.unop.hom S'.unop.hom
      (Over.w g.unop) (Over.w g.unop) =
    ((TauCeti.AlgebraicGeometry.pullbackSectionsPresheaf X).obj ⟨F, hF⟩).map g
      ((Scheme.Modules.pullbackObjUnitIso S.unop.hom).inv ≫ s)
  rw [TauCeti.AlgebraicGeometry.pullbackSectionsPresheaf_obj_map_apply]
  have naturality {Y Z : Scheme} (f : Z ⟶ Y) (q : Y ⟶ X) (r : Z ⟶ X) (w : f ≫ q = r)
      (s : (Scheme.Modules.pullback q).obj (𝟙_ X.Modules) ⟶ (Scheme.Modules.pullback q).obj F) :
      (Scheme.Modules.pullbackObjUnitIso r).inv ≫ Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          (F := Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) (M₁ := 𝟙_ X.Modules)
          (M₂ := F) (f₁ := q) (f₂ := q) s f r r w w =
        (Scheme.Modules.pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map
          ((Scheme.Modules.pullbackObjUnitIso q).inv ≫ s) ≫
            (Scheme.Modules.pullbackComp f q).hom.app F ≫ (Scheme.Modules.pullbackCongr w).hom.app F := by
    subst r
    simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, op_comp, Quiver.Hom.comp_toLoc,
      Pseudofunctor.mapComp'_eq_mapComp, Scheme.Modules.pullbackCongr, eqToIso_refl,
      Iso.refl_hom, NatTrans.id_app, Category.comp_id]
    change (Scheme.Modules.pullbackObjUnitIso (f ≫ q)).inv ≫
        (((Scheme.Modules.pullbackComp f q).inv.app _ ≫ 𝟙 _) ≫ (Scheme.Modules.pullback f).map s ≫
          (𝟙 _ ≫ (Scheme.Modules.pullbackComp f q).hom.app F)) = _
    rw [← Scheme.Modules.pullbackObjUnitIso_inv_comp f q]
    simp only [Category.comp_id, Category.id_comp, Functor.map_comp, Category.assoc,
      Iso.hom_inv_id_app_assoc]
  exact naturality _ _ _ (Over.w g.unop) s

private noncomputable def chosenSectionsIso {X : Scheme.{0}} (F : X.Modules)
    (hF : Scheme.Modules.isFiniteLocallyFree X F) :
    sections F ≅ (TauCeti.AlgebraicGeometry.pullbackSectionsPresheaf X).obj ⟨F, hF⟩ :=
  Classical.choose (sectionsPresheafIso_exists F hF)

private theorem chosenSectionsIso_inv {X : Scheme.{0}} (F : X.Modules)
    (hF : Scheme.Modules.isFiniteLocallyFree X F) (S : (Over X)ᵒᵖ)
    (s : 𝟙_ S.unop.left.Modules ⟶ (Scheme.Modules.pullback S.unop.hom).obj F) :
    (chosenSectionsIso F hF).inv.app S s =
      (Scheme.Modules.pullbackObjUnitIso S.unop.hom).hom ≫ s :=
  Classical.choose_spec (sectionsPresheafIso_exists F hF) S s

private noncomputable def pointIso {X : Scheme.{0}} (F : X.Modules)
    (hF : Scheme.Modules.isFiniteLocallyFree X F) :
    yoneda.obj ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj
        ((totalSpaceScheme X).obj ⟨F, hF⟩)) ≅ sections F :=
  (TauCeti.AlgebraicGeometry.totalSpaceHomIso X).app ⟨F, hF⟩ ≪≫
    (chosenSectionsIso F hF).symm

private theorem pointIso_app {X : Scheme.{0}} (F : X.Modules)
    (hF : Scheme.Modules.isFiniteLocallyFree X F) (T' : Over X)
    (t : T' ⟶ (MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj
      ((totalSpaceScheme X).obj ⟨F, hF⟩)) :
    (pointIso F hF).hom.app (op T') t =
      (Scheme.Modules.pullbackObjUnitIso T'.hom).hom ≫
        TauCeti.AlgebraicGeometry.totalSpaceHomEquiv ⟨F, hF⟩ T' t := by
  have h1 : (pointIso F hF).hom.app (op T') t =
      (chosenSectionsIso F hF).inv.app (op T')
        (((TauCeti.AlgebraicGeometry.totalSpaceHomIso X).app ⟨F, hF⟩).hom.app (op T') t) := rfl
  exact h1.trans ((congrArg (fun x ↦ (chosenSectionsIso F hF).inv.app (op T') x)
    (TauCeti.AlgebraicGeometry.totalSpaceHomIso_hom_app_app ⟨F, hF⟩ (op T') t)).trans
    (chosenSectionsIso_inv F hF (op T') _))

private lemma pointIso_comm {X : Scheme.{0}} (F : X.Modules)
    (hF : Scheme.Modules.isFiniteLocallyFree X F) :
    letI := @grpObjOfAddGrpObj _ _ _
      ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨F, hF⟩))
      (TauCeti.AlgebraicGeometry.addGrpObjTotalSpaceScheme ⟨F, hF⟩)
    IsCommMonObj ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj
      ((totalSpaceScheme X).obj ⟨F, hF⟩)) :=
  @isCommMonObj_grpObjOfAddGrpObj _ _ _ _
    ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨F, hF⟩))
    (TauCeti.AlgebraicGeometry.addGrpObjTotalSpaceScheme ⟨F, hF⟩)
    (TauCeti.AlgebraicGeometry.isCommAddMonObjTotalSpaceScheme ⟨F, hF⟩)

private lemma pointIso_add {X : Scheme.{0}} (F : X.Modules)
    (hF : Scheme.Modules.isFiniteLocallyFree X F) (T' : Over X)
    (a b : T' ⟶ (MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj
      ((totalSpaceScheme X).obj ⟨F, hF⟩)) :
    letI := @grpObjOfAddGrpObj _ _ _
      ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨F, hF⟩))
      (TauCeti.AlgebraicGeometry.addGrpObjTotalSpaceScheme ⟨F, hF⟩)
    (pointIso F hF).hom.app (op T') (a * b) =
      (pointIso F hF).hom.app (op T') a + (pointIso F hF).hom.app (op T') b := by
  rw [pointIso_app, pointIso_app, pointIso_app]
  rw [@grpObjOfAddGrpObj_mul_hom _ _ _
    ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨F, hF⟩)) T'
    (TauCeti.AlgebraicGeometry.addGrpObjTotalSpaceScheme ⟨F, hF⟩) a b]
  rw [TauCeti.AlgebraicGeometry.totalSpaceHomEquiv_lift_comp_add,
    CategoryTheory.Preadditive.comp_add]

private lemma chosenSectionsHom_compat {X : Scheme.{0}} {F G : X.Modules}
    {hF : Scheme.Modules.isFiniteLocallyFree X F}
    {hG : Scheme.Modules.isFiniteLocallyFree X G} (u : F ⟶ G) :
    yoneda.map ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).map
        ((totalSpaceScheme X).map
          (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u))) ≫
      ((TauCeti.AlgebraicGeometry.totalSpaceHomIso X).app ⟨G, hG⟩ ≪≫
        (chosenSectionsIso G hG).symm).hom =
    ((TauCeti.AlgebraicGeometry.totalSpaceHomIso X).app ⟨F, hF⟩ ≪≫
        (chosenSectionsIso F hF).symm).hom ≫ sectionsMap u := by
  have hnat : (TauCeti.AlgebraicGeometry.pullbackSectionsPresheaf X).map
        (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u) ≫
          (chosenSectionsIso G hG).inv =
      (chosenSectionsIso F hF).inv ≫ sectionsMap u := by
    refine NatTrans.ext (funext fun S ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
    show (chosenSectionsIso G hG).inv.app S
        (((TauCeti.AlgebraicGeometry.pullbackSectionsPresheaf X).map
          (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u)).app S s) =
      (sectionsMap u).app S ((chosenSectionsIso F hF).inv.app S s)
    calc (chosenSectionsIso G hG).inv.app S
            (((TauCeti.AlgebraicGeometry.pullbackSectionsPresheaf X).map
              (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u)).app S s)
        = (Scheme.Modules.pullbackObjUnitIso S.unop.hom).hom ≫
            (s ≫ (Scheme.Modules.pullback S.unop.hom).map u) :=
          (chosenSectionsIso_inv G hG S _).trans (congrArg
            ((Scheme.Modules.pullbackObjUnitIso S.unop.hom).hom ≫ ·)
            (TauCeti.AlgebraicGeometry.pullbackSectionsPresheaf_map_app_apply
              (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u) S s))
      _ = ((Scheme.Modules.pullbackObjUnitIso S.unop.hom).hom ≫ s) ≫
            (Scheme.Modules.pullback S.unop.hom).map u :=
          (Category.assoc _ _ _).symm
      _ = (sectionsMap u).app S ((chosenSectionsIso F hF).inv.app S s) :=
          (congrArg ((sectionsMap u).app S) (chosenSectionsIso_inv F hF S s)).symm
  have hτnat := (TauCeti.AlgebraicGeometry.totalSpaceHomIso X).hom.naturality
    (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u)
  calc yoneda.map ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).map
          ((totalSpaceScheme X).map
            (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u))) ≫
        ((TauCeti.AlgebraicGeometry.totalSpaceHomIso X).app ⟨G, hG⟩ ≪≫
          (chosenSectionsIso G hG).symm).hom
      = (yoneda.map ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).map
            ((totalSpaceScheme X).map
              (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u))) ≫
          ((TauCeti.AlgebraicGeometry.totalSpaceHomIso X).app ⟨G, hG⟩).hom) ≫
            (chosenSectionsIso G hG).inv :=
        (Category.assoc _ _ _).symm
    _ = (((TauCeti.AlgebraicGeometry.totalSpaceHomIso X).app ⟨F, hF⟩).hom ≫
          (TauCeti.AlgebraicGeometry.pullbackSectionsPresheaf X).map
            (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u)) ≫
            (chosenSectionsIso G hG).inv :=
        congrArg (· ≫ (chosenSectionsIso G hG).inv) hτnat
    _ = ((TauCeti.AlgebraicGeometry.totalSpaceHomIso X).app ⟨F, hF⟩).hom ≫
          ((TauCeti.AlgebraicGeometry.pullbackSectionsPresheaf X).map
            (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u) ≫
              (chosenSectionsIso G hG).inv) :=
        Category.assoc _ _ _
    _ = ((TauCeti.AlgebraicGeometry.totalSpaceHomIso X).app ⟨F, hF⟩).hom ≫
          ((chosenSectionsIso F hF).inv ≫ sectionsMap u) :=
        congrArg (((TauCeti.AlgebraicGeometry.totalSpaceHomIso X).app ⟨F, hF⟩).hom ≫ ·) hnat
    _ = ((TauCeti.AlgebraicGeometry.totalSpaceHomIso X).app ⟨F, hF⟩ ≪≫
          (chosenSectionsIso F hF).symm).hom ≫ sectionsMap u :=
        (Category.assoc _ _ _).symm

private lemma pointIso_compat {X : Scheme.{0}} {F G : X.Modules}
    {hF : Scheme.Modules.isFiniteLocallyFree X F}
    {hG : Scheme.Modules.isFiniteLocallyFree X G} (u : F ⟶ G) :
    yoneda.map ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).map
        ((totalSpaceScheme X).map
          (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u))) ≫
      (pointIso G hG).hom =
    (pointIso F hF).hom ≫ sectionsMap u := by
  exact chosenSectionsHom_compat (hF := hF) (hG := hG) u

private lemma pointIso_isMonHom {X : Scheme.{0}} {F G : X.Modules}
    {hF : Scheme.Modules.isFiniteLocallyFree X F}
    {hG : Scheme.Modules.isFiniteLocallyFree X G} (u : F ⟶ G) :
    letI := @grpObjOfAddGrpObj _ _ _
      ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨F, hF⟩))
      (TauCeti.AlgebraicGeometry.addGrpObjTotalSpaceScheme ⟨F, hF⟩)
    letI := @grpObjOfAddGrpObj _ _ _
      ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨G, hG⟩))
      (TauCeti.AlgebraicGeometry.addGrpObjTotalSpaceScheme ⟨G, hG⟩)
    IsMonHom ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).map
      ((totalSpaceScheme X).map
        (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u))) := by
  apply @isMonHom_grpObjOfAddGrpObj _ _ _
    ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨F, hF⟩))
    ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨G, hG⟩))
    (TauCeti.AlgebraicGeometry.addGrpObjTotalSpaceScheme ⟨F, hF⟩)
    (TauCeti.AlgebraicGeometry.addGrpObjTotalSpaceScheme ⟨G, hG⟩)
    ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).map ((totalSpaceScheme X).map
      (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u)))
    (TauCeti.AlgebraicGeometry.isAddMonHom_totalSpaceScheme_map
      (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u))

private lemma pointIso_map_add {X : Scheme.{0}} {F G : X.Modules}
    {hF : Scheme.Modules.isFiniteLocallyFree X F}
    {hG : Scheme.Modules.isFiniteLocallyFree X G} (u u' : F ⟶ G) :
    letI := @grpObjOfAddGrpObj _ _ _
      ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨G, hG⟩))
      (TauCeti.AlgebraicGeometry.addGrpObjTotalSpaceScheme ⟨G, hG⟩)
    (MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).map ((totalSpaceScheme X).map
        (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) (u + u'))) =
      ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).map ((totalSpaceScheme X).map
        (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u))) *
      ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).map ((totalSpaceScheme X).map
        (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u'))) := by
  apply (TauCeti.AlgebraicGeometry.totalSpaceHomEquiv ⟨G, hG⟩
    ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨F, hF⟩))).injective
  rw [@grpObjOfAddGrpObj_mul_hom _ _ _
    ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨G, hG⟩))
    ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨F, hF⟩))
    (TauCeti.AlgebraicGeometry.addGrpObjTotalSpaceScheme ⟨G, hG⟩)
    ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).map ((totalSpaceScheme X).map
      (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u)))
    ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).map ((totalSpaceScheme X).map
      (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u')))]
  rw [TauCeti.AlgebraicGeometry.totalSpaceHomEquiv_lift_comp_add]
  have hstep (v : F ⟶ G) :
      TauCeti.AlgebraicGeometry.totalSpaceHomEquiv ⟨G, hG⟩
        ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨F, hF⟩))
        ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).map ((totalSpaceScheme X).map
          (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) v))) =
      TauCeti.AlgebraicGeometry.totalSpaceHomEquiv ⟨F, hF⟩
        ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨F, hF⟩))
        (𝟙 ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj
          ((totalSpaceScheme X).obj ⟨F, hF⟩))) ≫
        (Scheme.Modules.pullback
          ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj
            ((totalSpaceScheme X).obj ⟨F, hF⟩)).hom).map v := by
    rw [← Category.id_comp ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).map
      ((totalSpaceScheme X).map
        (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) v)))]
    exact TauCeti.AlgebraicGeometry.totalSpaceHomEquiv_comp_map
      (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) v)
      ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨F, hF⟩))
      (𝟙 ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj
        ((totalSpaceScheme X).obj ⟨F, hF⟩)))
  rw [hstep (u + u'), hstep u, hstep u', CategoryTheory.Functor.map_add,
    CategoryTheory.Preadditive.comp_add]

private lemma pointIso_biprod_isIso {X : Scheme.{0}} (F G : X.Modules)
    (hF : Scheme.Modules.isFiniteLocallyFree X F)
    (hG : Scheme.Modules.isFiniteLocallyFree X G) :
    ∃ hFG : Scheme.Modules.isFiniteLocallyFree X (F ⊞ G),
      IsIso (CartesianMonoidalCategory.lift
        ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).map ((totalSpaceScheme X).map
          (ObjectProperty.homMk (X := ⟨F ⊞ G, hFG⟩) (Y := ⟨F, hF⟩) biprod.fst)))
        ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).map ((totalSpaceScheme X).map
          (ObjectProperty.homMk (X := ⟨F ⊞ G, hFG⟩) (Y := ⟨G, hG⟩) biprod.snd)))) := by
  let hFG : Scheme.Modules.isFiniteLocallyFree X (F ⊞ G) :=
    ⟨@AlgebraicGeometry.Scheme.Modules.isLocallyFree_biprod _ F G hF.1 hG.1,
      @AlgebraicGeometry.Scheme.Modules.isFinitePresentation_biprod _ F G hF.2 hG.2⟩
  refine ⟨hFG, ?_⟩
  let b : BinaryBicone (⟨F, hF⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X) ⟨G, hG⟩ :=
    { pt := ⟨F ⊞ G, hFG⟩
      fst := ObjectProperty.homMk biprod.fst
      snd := ObjectProperty.homMk biprod.snd
      inl := ObjectProperty.homMk biprod.inl
      inr := ObjectProperty.homMk biprod.inr
      inl_fst := by
        refine ObjectProperty.hom_ext (P := Scheme.Modules.isFiniteLocallyFree X) ?_
        exact biprod.inl_fst
      inl_snd := by
        refine ObjectProperty.hom_ext (P := Scheme.Modules.isFiniteLocallyFree X) ?_
        exact biprod.inl_snd
      inr_fst := by
        refine ObjectProperty.hom_ext (P := Scheme.Modules.isFiniteLocallyFree X) ?_
        exact biprod.inr_fst
      inr_snd := by
        refine ObjectProperty.hom_ext (P := Scheme.Modules.isFiniteLocallyFree X) ?_
        exact biprod.inr_snd }
  have hb : b.IsBilimit := by
    refine CategoryTheory.Limits.isBinaryBilimitOfTotal b ?_
    refine ObjectProperty.hom_ext (P := Scheme.Modules.isFiniteLocallyFree X) ?_
    change biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (F ⊞ G)
    exact CategoryTheory.Limits.biprod.total
  let hl := TauCeti.AlgebraicGeometry.totalSpaceSchemeBinaryFanIsLimit hb
  let iso := hl.conePointUniqueUpToIso
    (CategoryTheory.CartesianMonoidalCategory.tensorProductIsBinaryProduct
      ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨F, hF⟩))
      ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨G, hG⟩)))
  have hiso : iso.hom = CartesianMonoidalCategory.lift
      ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).map ((totalSpaceScheme X).map b.fst))
      ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).map ((totalSpaceScheme X).map b.snd)) := by
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext
    · rw [CategoryTheory.CartesianMonoidalCategory.lift_fst]
      exact CategoryTheory.Limits.IsLimit.conePointUniqueUpToIso_hom_comp hl
        (CategoryTheory.CartesianMonoidalCategory.tensorProductIsBinaryProduct
          ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨F, hF⟩))
          ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨G, hG⟩))) ⟨.left⟩
    · rw [CategoryTheory.CartesianMonoidalCategory.lift_snd]
      exact CategoryTheory.Limits.IsLimit.conePointUniqueUpToIso_hom_comp hl
        (CategoryTheory.CartesianMonoidalCategory.tensorProductIsBinaryProduct
          ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨F, hF⟩))
          ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj ((totalSpaceScheme X).obj ⟨G, hG⟩))) ⟨.right⟩
  rw [← hiso]
  exact CategoryTheory.Iso.isIso_hom iso

private lemma pointIso_baseChange {X : Scheme.{0}} (F : X.Modules)
    (hF : Scheme.Modules.isFiniteLocallyFree X F)
    (T'' : Over (Spec (CommRingCat.of ℂ))) (f : T''.left ⟶ X) :
    ∃ hF' : Scheme.Modules.isFiniteLocallyFree T''.left
        ((Scheme.Modules.pullback f).obj F),
      Nonempty ((MorphismProperty.Over.forget _ _ T''.left).obj
        ((totalSpaceScheme T''.left).obj ⟨_, hF'⟩) ≅
        (Over.pullback f).obj ((MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme.{0}) ⊤ X).obj
          ((totalSpaceScheme X).obj ⟨F, hF⟩))) := by
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X := ⟨F, hF⟩
  let E' := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback f).obj E
  have hobj : E'.obj = (Scheme.Modules.pullback f).obj F :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj f E
  have hF' : Scheme.Modules.isFiniteLocallyFree T''.left
      ((Scheme.Modules.pullback f).obj F) := by
    rw [← hobj]
    exact E'.property
  have hE' : E' = ⟨(Scheme.Modules.pullback f).obj F, hF'⟩ :=
    CategoryTheory.ObjectProperty.FullSubcategory.ext hobj
  have hsrc : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback f ⋙
      totalSpaceScheme T''.left).obj E =
      (totalSpaceScheme T''.left).obj
        ⟨(Scheme.Modules.pullback f).obj F, hF'⟩ := by
    change (totalSpaceScheme T''.left).obj E' =
      (totalSpaceScheme T''.left).obj
        ⟨(Scheme.Modules.pullback f).obj F, hF'⟩
    rw [hE']
  letI : MorphismProperty.HasPullbacksAlong (@IsAffineHom) f :=
    TauCeti.AlgebraicGeometry.instHasPullbacksAlongSchemeIsAffineHom_tauCeti f
  letI : MorphismProperty.IsStableUnderBaseChangeAlong (@IsAffineHom) f :=
    TauCeti.AlgebraicGeometry.instIsStableUnderBaseChangeAlongSchemeIsAffineHom_tauCeti f
  refine ⟨hF', ?_⟩
  exact ⟨(MorphismProperty.Over.forget _ _ T''.left).mapIso
      (hsrc ▸ (TauCeti.AlgebraicGeometry.totalSpaceSchemeBaseChangeIso f).app E) ≪≫
    (CategoryTheory.MorphismProperty.Over.pullbackCompForgetIso
      (P := @IsAffineHom) (Q := ⊤) f).app
        ((totalSpaceScheme X).obj E)⟩

open MonObj in
/-- (b) `V(F)` is a commutative group scheme over `T` whose law is addition of sections; `V(u)`
is `Γ(T', g^*u)` on points and a homomorphism; `V(u + u') = V(u) + V(u')`;
`V(F ⊕ G) = V(F) ×_T V(G)`; `V(h^*F) = V(F) ×_T T''`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.group_scheme_structure"]
theorem vectorGroupScheme_group (T : Over (Spec (CommRingCat.of ℂ))) :
    let V := totalSpaceScheme T.left ⋙ MorphismProperty.Over.forget _ _ T.left
    ∃ (e : ∀ (F : T.left.Modules) (hF : Scheme.Modules.isFiniteLocallyFree _ F),
        yoneda.obj (V.obj ⟨F, hF⟩) ≅ sections F)
      (grp : ∀ (F : T.left.Modules) (hF : Scheme.Modules.isFiniteLocallyFree _ F), GrpObj (V.obj ⟨F, hF⟩)),
      (∀ F hF, letI := grp F hF; IsCommMonObj (V.obj ⟨F, hF⟩)) ∧
      (∀ F hF (T' : Over T.left) (a b : T' ⟶ V.obj ⟨F, hF⟩), letI := grp F hF;
        (e F hF).hom.app (op T') (a * b) =
          (e F hF).hom.app (op T') a + (e F hF).hom.app (op T') b) ∧
      (∀ F G hF hG (u : F ⟶ G),
        yoneda.map (V.map (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u)) ≫
          (e G hG).hom = (e F hF).hom ≫ sectionsMap u) ∧
      (∀ F G hF hG (u : F ⟶ G), letI := grp F hF; letI := grp G hG;
        IsMonHom (V.map (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u))) ∧
      (∀ F G hF hG (u u' : F ⟶ G), letI := grp G hG;
        V.map (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) (u + u')) =
          V.map (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u) *
            V.map (ObjectProperty.homMk (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩) u')) ∧
      (∀ (F G : T.left.Modules) hF hG, ∃ hFG : Scheme.Modules.isFiniteLocallyFree _ (F ⊞ G),
        IsIso (CartesianMonoidalCategory.lift
          (V.map (ObjectProperty.homMk (X := ⟨F ⊞ G, hFG⟩) (Y := ⟨F, hF⟩) biprod.fst))
          (V.map (ObjectProperty.homMk (X := ⟨F ⊞ G, hFG⟩) (Y := ⟨G, hG⟩) biprod.snd)))) ∧
      (∀ F hF (T'' : Over (Spec (CommRingCat.of ℂ))) (h : T'' ⟶ T),
        ∃ hF' : Scheme.Modules.isFiniteLocallyFree _ ((Scheme.Modules.pullback h.left).obj F),
          Nonempty ((MorphismProperty.Over.forget _ _ T''.left).obj
            ((totalSpaceScheme T''.left).obj ⟨_, hF'⟩) ≅
              (Over.pullback h.left).obj (V.obj ⟨F, hF⟩))) := by
  intro V
  refine ⟨fun F hF => pointIso (X := T.left) F hF,
    fun F hF => @grpObjOfAddGrpObj _ _ _
      ((MorphismProperty.Over.forget _ _ T.left).obj
        ((totalSpaceScheme T.left).obj ⟨F, hF⟩))
      (TauCeti.AlgebraicGeometry.addGrpObjTotalSpaceScheme ⟨F, hF⟩),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F hF
    exact pointIso_comm F hF
  · intro F hF T' a b
    exact pointIso_add F hF T' a b
  · intro F G hF hG u
    exact pointIso_compat (hF := hF) (hG := hG) u
  · intro F G hF hG u
    exact pointIso_isMonHom (hF := hF) (hG := hG) u
  · intro F G hF hG u u'
    exact pointIso_map_add (hF := hF) (hG := hG) u u'
  · intro F G hF hG
    exact pointIso_biprod_isIso F G hF hG
  · intro F hF T'' h
    exact pointIso_baseChange F hF T'' h.left

/-- The structure-functions presheaf on the actual big fppf site over `T` is a sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.sheaf_of_modules.structure_ring_is_sheaf"]
theorem structureRing_isSheaf {T : Over (Spec (CommRingCat.of ℂ))} :
    Presheaf.IsSheaf ((Scheme.fppfTopology.over (Spec (CommRingCat.of ℂ))).over T) ((Over.iteratedSliceForward T).op ⋙ (AlgebraicGeometry.Scheme.bigStructureSheaf T.left).obj ⋙
      forget CommRingCat) := by
  have h : Presheaf.IsSheaf (Scheme.fppfTopology.over T.left)
      (AlgebraicGeometry.Scheme.bigStructureSheaf T.left).obj :=
    ((Scheme.fppfTopology.overPullback CommRingCat T.left).obj
      ⟨Scheme.Γ, Scheme.fppfTopology.isSheaf_Γ⟩).property
  exact (Over.iteratedSliceForward T).op_comp_isSheaf_of_isSheaf
    ((Scheme.fppfTopology.over (Spec (CommRingCat.of ℂ))).over T) (Scheme.fppfTopology.over T.left)
    ((AlgebraicGeometry.Scheme.bigStructureSheaf T.left).obj ⋙ forget CommRingCat)
    (Presheaf.isSheaf_comp_of_isSheaf (Scheme.fppfTopology.over T.left)
      (AlgebraicGeometry.Scheme.bigStructureSheaf T.left).obj (forget CommRingCat) h)

/-- For an actual `O_T`-module `F`, its pullback-module sections presheaf on the actual big fppf
site over `T`, transported along `Over.iteratedSliceForward T`, is a sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.sheaf_of_modules.sections_is_sheaf"]
theorem sections_isSheaf {T : Over (Spec (CommRingCat.of ℂ))} (F : T.left.Modules) :
    Scheme.Modules.isFiniteLocallyFree _ F →
      Presheaf.IsSheaf ((Scheme.fppfTopology.over (Spec (CommRingCat.of ℂ))).over T) ((Over.iteratedSliceForward T).op ⋙ sections F) := by
  intro hF
  have hunit : Scheme.Modules.isFiniteLocallyFree T.left (𝟙_ T.left.Modules) := by
    exact ObjectProperty.prop_unit (Scheme.Modules.isFiniteLocallyFree T.left)
  have h : Presheaf.IsSheaf (Scheme.fppfTopology.over T.left) (sections F) := by
    change Presheaf.IsSheaf (Scheme.fppfTopology.over T.left)
      ((Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁).presheafHom
        (𝟙_ T.left.Modules) F)
    exact finiteLocallyFree_presheafHom_isSheaf T.left (𝟙_ T.left.Modules) F hunit hF
  exact (Over.iteratedSliceForward T).op_comp_isSheaf_of_isSheaf
    ((Scheme.fppfTopology.over (Spec (CommRingCat.of ℂ))).over T) (Scheme.fppfTopology.over T.left) (sections F) h

/-- Restriction in the pullback-module sections presheaf preserves addition. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.sheaf_of_modules.restriction_additive_semilinear.restriction_additive"]
theorem sectionsRestriction_additive {T : Over (Spec (CommRingCat.of ℂ))}
    (F : T.left.Modules) :
    ∀ {T₁ T₂ : Over T.left} (h : T₁ ⟶ T₂) (s s' : (sections F).obj (op T₂)),
      (sections F).map h.op (s + s') =
        (sections F).map h.op s + (sections F).map h.op s' := by
  intro T₁ T₂ h s s'
  have key : ∀ {A B : T₁.left.Modules} {M N : T₂.left.Modules}
      (α : A ⟶ (Scheme.Modules.pullback h.left).obj M)
      (β : (Scheme.Modules.pullback h.left).obj N ⟶ B) (t t' : M ⟶ N),
      α ≫ (Scheme.Modules.pullback h.left).map (t + t') ≫ β =
        α ≫ (Scheme.Modules.pullback h.left).map t ≫ β +
          α ≫ (Scheme.Modules.pullback h.left).map t' ≫ β := by
    intro A B M N α β t t'
    rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
  exact key _ _ s s'

/-- Restriction in the pullback-module sections presheaf is linear over pulled-back global
functions. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.sheaf_of_modules.restriction_additive_semilinear.restriction_semilinear"]
theorem sectionsRestriction_semilinear {T : Over (Spec (CommRingCat.of ℂ))}
    (F : T.left.Modules) :
    ∀ {T₁ T₂ : Over T.left} (h : T₁ ⟶ T₂) (r : Γ(T₂.left, ⊤))
        (s : (sections F).obj (op T₂)),
      (sections F).map h.op (s ≫ Scheme.Modules.globalSectionsSmul _ r) =
        (sections F).map h.op s ≫ Scheme.Modules.globalSectionsSmul _ (h.left.appTop r) := by
  intro T₁ T₂ h r s
  have pushforward_map_globalSectionsSmul {X Y : Scheme.{0}} (f : X ⟶ Y) (N : X.Modules)
      (r : Γ(Y, ⊤)) :
      (Scheme.Modules.pushforward f).map (N.globalSectionsSmul (f.appTop r)) =
        ((Scheme.Modules.pushforward f).obj N).globalSectionsSmul r := by
    ext U x
    rw [Scheme.Modules.pushforward_map_app, Scheme.Modules.globalSectionsSmul_app,
      Scheme.Modules.globalSectionsSmul_app]
    rw [Scheme.Modules.smul_apply]
    erw [Scheme.Modules.smul_apply]
    have e : f.app U (Y.presheaf.map U.leTop.op r) =
        X.presheaf.map (f ⁻¹ᵁ U).leTop.op (f.appTop r) :=
      ConcreteCategory.congr_hom (f.naturality U.leTop.op) r
    rw [← e]
    rfl
  have pullback_map_globalSectionsSmul {X Y : Scheme.{0}} (f : X ⟶ Y) (M : Y.Modules)
      (r : Γ(Y, ⊤)) :
      (Scheme.Modules.pullback f).map (M.globalSectionsSmul r) =
        ((Scheme.Modules.pullback f).obj M).globalSectionsSmul (f.appTop r) := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, pushforward_map_globalSectionsSmul]
    exact ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality
      (M.globalSectionsSmul r)).symm.trans (Scheme.Modules.globalSectionsSmul_naturality _ r)
  have key : ∀ {A B : T₁.left.Modules} {M N : T₂.left.Modules}
      (α : A ⟶ (Scheme.Modules.pullback h.left).obj M)
      (β : (Scheme.Modules.pullback h.left).obj N ⟶ B) (t : M ⟶ N),
      α ≫ (Scheme.Modules.pullback h.left).map (t ≫ N.globalSectionsSmul r) ≫ β =
        (α ≫ (Scheme.Modules.pullback h.left).map t ≫ β) ≫
          B.globalSectionsSmul (h.left.appTop r) := by
    intro A B M N α β t
    rw [Functor.map_comp, pullback_map_globalSectionsSmul, Category.assoc, Category.assoc,
      Category.assoc, Scheme.Modules.globalSectionsSmul_naturality]
  exact key _ _ s

/-- Restrictions in the actual pullback-module sections presheaf are additive and semilinear over
the pullback of global functions. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.sheaf_of_modules.restriction_additive_semilinear"]
theorem sectionsRestriction_additive_semilinear {T : Over (Spec (CommRingCat.of ℂ))}
    (F : T.left.Modules) :
    ∀ {T₁ T₂ : Over T.left} (h : T₁ ⟶ T₂) (r : Γ(T₂.left, ⊤))
        (s s' : (sections F).obj (op T₂)),
      (sections F).map h.op (s + s') = (sections F).map h.op s + (sections F).map h.op s' ∧
      (sections F).map h.op (s ≫ Scheme.Modules.globalSectionsSmul _ r) =
        (sections F).map h.op s ≫ Scheme.Modules.globalSectionsSmul _ (h.left.appTop r) := by
  intro T₁ T₂ h r s s'
  exact ⟨sectionsRestriction_additive F h s s',
    sectionsRestriction_semilinear F h r s⟩

/-- (c) On `T_fl`, `𝒪_{T_fl}` and `𝕍(F)` are sheaves, the restriction maps of `𝕍(F)` are additive
and semilinear over `𝒪_{T_fl}` (so `𝕍(F)` is a sheaf of `𝒪_{T_fl}`-modules), and `𝕍(u)` is
`𝒪_{T_fl}`-linear. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.sheaf_of_modules"]
theorem sections_sheaf_of_modules {T : Over (Spec (CommRingCat.of ℂ))}
    (F : T.left.Modules) (hF : Scheme.Modules.isFiniteLocallyFree _ F) :
    Presheaf.IsSheaf ((Scheme.fppfTopology.over (Spec (CommRingCat.of ℂ))).over T) ((Over.iteratedSliceForward T).op ⋙ (AlgebraicGeometry.Scheme.bigStructureSheaf T.left).obj ⋙
      forget CommRingCat) ∧
    Presheaf.IsSheaf ((Scheme.fppfTopology.over (Spec (CommRingCat.of ℂ))).over T) ((Over.iteratedSliceForward T).op ⋙ sections F) ∧
    (∀ {T₁ T₂ : Over T.left} (h : T₁ ⟶ T₂) (r : Γ(T₂.left, ⊤))
        (s s' : (sections F).obj (op T₂)),
      (sections F).map h.op (s + s') = (sections F).map h.op s + (sections F).map h.op s' ∧
      (sections F).map h.op (s ≫ Scheme.Modules.globalSectionsSmul _ r) =
        (sections F).map h.op s ≫ Scheme.Modules.globalSectionsSmul _ (h.left.appTop r)) ∧
    ∀ {G : T.left.Modules} (u : F ⟶ G) (T' : Over T.left) (r : Γ(T'.left, ⊤))
        (s s' : (sections F).obj (op T')),
      (sectionsMap u).app (op T') (s + s') =
        (sectionsMap u).app (op T') s + (sectionsMap u).app (op T') s' ∧
      (sectionsMap u).app (op T') (s ≫ Scheme.Modules.globalSectionsSmul _ r) =
        (sectionsMap u).app (op T') s ≫ Scheme.Modules.globalSectionsSmul _ r := by
  refine ⟨structureRing_isSheaf, sections_isSheaf F hF,
    sectionsRestriction_additive_semilinear F, ?_⟩
  intro G u T' r s s'
  constructor
  · simp [sectionsMap]
  · change (s ≫ ((Scheme.Modules.pullback T'.hom).obj F).globalSectionsSmul r) ≫
        (Scheme.Modules.pullback T'.hom).map u =
      s ≫ (Scheme.Modules.pullback T'.hom).map u ≫
        ((Scheme.Modules.pullback T'.hom).obj G).globalSectionsSmul r
    rw [Category.assoc, Scheme.Modules.globalSectionsSmul_naturality]

end HodgeAtoms.VectorGroupScheme
