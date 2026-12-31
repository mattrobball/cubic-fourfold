module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.linearization.api
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.pullback_iso
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.conormal_iso
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.dual_weight_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_epi
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.conormal_laws
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.action_squares
import TauCeti.CategoryTheory.Linear.FullSubcategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_scheme

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The specialized normal action at a torus point `s`: pull the normal
linearization pullback isomorphism back along the section `(s, id)` of the
action product and transport along the pullback identifications to a map
`(pullback (𝟙 Z.left)).obj N ⟶ N`, where `N` is the normal bundle (the dual
of the conormal sheaf) of `i`. -/
noncomputable def bigJFixedSpecializedNormalMap {Z W : Over S}
    [ModObj (T₀).X Z] [ModObj (T₀).X W] (i : Z ⟶ W) [IsClosedImmersion i.left]
    [IsModHom (T₀).X i]
    (hC : Scheme.Modules.isFiniteLocallyFree Z.left i.left.conormal.obj)
    [IsLocallyNoetherian Z.left]
    (hσa : ∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) = 𝟙 Z.left)
    (s : 𝟙_ (Over S) ⟶ (T₀).X) :
    (Scheme.Modules.pullback (𝟙 Z.left)).obj
        (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩).obj ⟶
      (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩).obj := by
  letI : Flat (T₀).X.hom := by
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
  let σo : Z ⟶ (T₀).X ⊗ Z := (λ_ Z).inv ≫ (s ▷ Z)
  let σ : Z.left ⟶ ((T₀).X ⊗ Z).left := σo.left
  let a := (ModObj.smul (M := (T₀).X) (X := Z)).left
  let q := (snd (T₀).X Z).left
  have hσq : σ ≫ q = 𝟙 Z.left := by
    have h : σo ≫ snd (T₀).X Z = 𝟙 Z := by simp [σo]
    exact congrArg Over.Hom.left h
  have hσa' : σ ≫ a = 𝟙 Z.left := hσa s
  letI : ModObj (T₀).X (Over.mk Z.hom) := inferInstanceAs (ModObj (T₀).X Z)
  letI : ModObj (T₀).X (Over.mk W.hom) := inferInstanceAs (ModObj (T₀).X W)
  let L := equivariantNormalLinearization (G := (T₀).X) i hC
  exact (Scheme.Modules.pullbackCongr hσa'.symm).hom.app
      (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩).obj ≫
    (Scheme.Modules.pullbackComp σ a).inv.app
      (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩).obj ≫
    (Scheme.Modules.pullback σ).map L.pullbackIso.hom ≫
    (Scheme.Modules.pullbackComp σ q).hom.app
      (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩).obj ≫
    (Scheme.Modules.pullbackCongr hσq).hom.app
      (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩).obj ≫
    (Scheme.Modules.pullbackId Z.left).hom.app
      (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩).obj

/-- The specialized conormal action at a torus point `s`, defined by the same
specialization of the equivariant conormal pullback isomorphism. -/
noncomputable def bigJFixedSpecializedConormalMap {Z W : Over S}
    [ModObj (T₀).X Z] [ModObj (T₀).X W] (i : Z ⟶ W) [IsClosedImmersion i.left]
    [IsModHom (T₀).X i]
    (hσa : ∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) = 𝟙 Z.left)
    (s : 𝟙_ (Over S) ⟶ (T₀).X) :
    (Scheme.Modules.pullback (𝟙 Z.left)).obj i.left.conormal.obj ⟶
      i.left.conormal.obj := by
  letI : Flat (T₀).X.hom := by
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
  let σo : Z ⟶ (T₀).X ⊗ Z := (λ_ Z).inv ≫ (s ▷ Z)
  let σ : Z.left ⟶ ((T₀).X ⊗ Z).left := σo.left
  let a := (ModObj.smul (M := (T₀).X) (X := Z)).left
  let q := (snd (T₀).X Z).left
  have hσq : σ ≫ q = 𝟙 Z.left := by
    have h : σo ≫ snd (T₀).X Z = 𝟙 Z := by simp [σo]
    exact congrArg Over.Hom.left h
  have hσa' : σ ≫ a = 𝟙 Z.left := hσa s
  exact (Scheme.Modules.pullbackCongr hσa'.symm).hom.app i.left.conormal.obj ≫
    (Scheme.Modules.pullbackComp σ a).inv.app i.left.conormal.obj ≫
    (Scheme.Modules.pullback σ).map (equivariantConormalPullbackIso (G := (T₀).X) i).hom ≫
    (Scheme.Modules.pullbackComp σ q).hom.app i.left.conormal.obj ≫
    (Scheme.Modules.pullbackCongr hσq).hom.app i.left.conormal.obj ≫
    (Scheme.Modules.pullbackId Z.left).hom.app i.left.conormal.obj



/-- The specialized conormal action at a torus point `s`, as a morphism of
finite locally free sheaves. -/
noncomputable def bigJFixedSpecializedConormalMapFLF {Z W : Over S}
    [ModObj (T₀).X Z] [ModObj (T₀).X W] (i : Z ⟶ W) [IsClosedImmersion i.left]
    [IsModHom (T₀).X i]
    (hC : Scheme.Modules.isFiniteLocallyFree Z.left i.left.conormal.obj)
    (hσa : ∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) = 𝟙 Z.left)
    (s : 𝟙_ (Over S) ⟶ (T₀).X) :
    (FiniteLocallyFreeSheaf.pullback (𝟙 Z.left)).obj ⟨i.left.conormal.obj, hC⟩ ⟶
      ⟨i.left.conormal.obj, hC⟩ := by
  letI : Flat (T₀).X.hom := by
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
  let σo : Z ⟶ (T₀).X ⊗ Z := (λ_ Z).inv ≫ (s ▷ Z)
  let σ : Z.left ⟶ ((T₀).X ⊗ Z).left := σo.left
  let a := (ModObj.smul (M := (T₀).X) (X := Z)).left
  let q := (snd (T₀).X Z).left
  have hσq : σ ≫ q = 𝟙 Z.left := by
    have h : σo ≫ snd (T₀).X Z = 𝟙 Z := by simp [σo]
    exact congrArg Over.Hom.left h
  have hσa' : σ ≫ a = 𝟙 Z.left := hσa s
  let C : FiniteLocallyFreeSheaf Z.left := ⟨i.left.conormal.obj, hC⟩
  let e : (FiniteLocallyFreeSheaf.pullback a).obj C ≅
      (FiniteLocallyFreeSheaf.pullback q).obj C :=
    ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a C) ≪≫
      equivariantConormalPullbackIso (G := (T₀).X) i ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q C).symm)
  exact (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm C).hom ≫
    (FiniteLocallyFreeSheaf.pullbackComp σ a).inv.app C ≫
    (FiniteLocallyFreeSheaf.pullback σ).map e.hom ≫
    (FiniteLocallyFreeSheaf.pullbackComp σ q).hom.app C ≫
    (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq C).hom ≫
    (FiniteLocallyFreeSheaf.pullbackId Z.left).hom.app C

/-- The specialized normal action at a torus point `s`, as a morphism of
finite locally free sheaves. -/
noncomputable def bigJFixedSpecializedNormalMapFLF {Z W : Over S}
    [ModObj (T₀).X Z] [ModObj (T₀).X W] (i : Z ⟶ W) [IsClosedImmersion i.left]
    [IsModHom (T₀).X i]
    (hC : Scheme.Modules.isFiniteLocallyFree Z.left i.left.conormal.obj)
    [IsLocallyNoetherian Z.left]
    (hσa : ∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) = 𝟙 Z.left)
    (s : 𝟙_ (Over S) ⟶ (T₀).X) :
    (FiniteLocallyFreeSheaf.pullback (𝟙 Z.left)).obj
        (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) ⟶
      FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩ := by
  letI : Flat (T₀).X.hom := by
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
  let σo : Z ⟶ (T₀).X ⊗ Z := (λ_ Z).inv ≫ (s ▷ Z)
  let σ : Z.left ⟶ ((T₀).X ⊗ Z).left := σo.left
  let a := (ModObj.smul (M := (T₀).X) (X := Z)).left
  let q := (snd (T₀).X Z).left
  have hσq : σ ≫ q = 𝟙 Z.left := by
    have h : σo ≫ snd (T₀).X Z = 𝟙 Z := by simp [σo]
    exact congrArg Over.Hom.left h
  have hσa' : σ ≫ a = 𝟙 Z.left := hσa s
  let N : FiniteLocallyFreeSheaf Z.left :=
    FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩
  exact (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm N).hom ≫
    (FiniteLocallyFreeSheaf.pullbackComp σ a).inv.app N ≫
    (FiniteLocallyFreeSheaf.pullback σ).map
      (equivariantNormalPullbackIso (G := (T₀).X) i hC).hom ≫
    (FiniteLocallyFreeSheaf.pullbackComp σ q).hom.app N ≫
    (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq N).hom ≫
    (FiniteLocallyFreeSheaf.pullbackId Z.left).hom.app N


instance bigJFixedSpecializedConormalMapFLF_isIso {Z W : Over S}
    [ModObj (T₀).X Z] [ModObj (T₀).X W] (i : Z ⟶ W) [IsClosedImmersion i.left]
    [IsModHom (T₀).X i]
    (hC : Scheme.Modules.isFiniteLocallyFree Z.left i.left.conormal.obj)
    (hσa : ∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) = 𝟙 Z.left)
    (s : 𝟙_ (Over S) ⟶ (T₀).X) :
    IsIso (bigJFixedSpecializedConormalMapFLF i hC hσa s) := by
  unfold bigJFixedSpecializedConormalMapFLF
  infer_instance

instance bigJFixedSpecializedNormalMapFLF_isIso {Z W : Over S}
    [ModObj (T₀).X Z] [ModObj (T₀).X W] (i : Z ⟶ W) [IsClosedImmersion i.left]
    [IsModHom (T₀).X i]
    (hC : Scheme.Modules.isFiniteLocallyFree Z.left i.left.conormal.obj)
    [IsLocallyNoetherian Z.left]
    (hσa : ∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) = 𝟙 Z.left)
    (s : 𝟙_ (Over S) ⟶ (T₀).X) :
    IsIso (bigJFixedSpecializedNormalMapFLF i hC hσa s) := by
  unfold bigJFixedSpecializedNormalMapFLF
  infer_instance

/-- Dual transfer: if the specialized normal action difference at `t` (against
the unit point) is an isomorphism, then the conormal action difference between
the action-by-`t` square and the identity square is epic. -/
theorem bigJFixed_conormal_epi_of_normal_iso {Z W : Over S}
    [ModObj (T₀).X Z] [ModObj (T₀).X W] (i : Z ⟶ W) [IsClosedImmersion i.left]
    [IsModHom (T₀).X i] [IsLocallyNoetherian Z.left]
    (hC : Scheme.Modules.isFiniteLocallyFree Z.left i.left.conormal.obj)
    (hz : ∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      ((((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) = 𝟙 Z.left))
    (t : 𝟙_ (Over S) ⟶ (T₀).X)
    (ca : i.left ≫ ((SemiCartesianMonoidalCategory.toUnit W ≫ t) • (𝟙 W)).left =
      𝟙 _ ≫ i.left)
    (cb : i.left ≫ 𝟙 W.left = 𝟙 _ ≫ i.left)
    (hN : IsIso (bigJFixedSpecializedNormalMap i hC hz t -
      bigJFixedSpecializedNormalMap i hC hz η[(T₀).X])) :
    Epi (conormalSquareMap ca - conormalSquareMap cb) := by
  classical
  letI : Flat (T₀).X.hom := by
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
  -- The identity-square conormal map is epic.
  have hcb_epi : Epi (conormalSquareMap cb) := bigJFixed_conormal_epi cb
  -- Specialized conormal at the unit point is the identity transport.
  have hCAη : bigJFixedSpecializedConormalMap i hz η[(T₀).X] =
      (Scheme.Modules.pullbackId Z.left).hom.app i.left.conormal.obj := by
    have hunit := equivariantConormalPullbackIso_unit (G := (T₀).X) i
    apply (cancel_epi ((Scheme.Modules.pullbackId Z.left).inv.app i.left.conormal.obj)).mp
    have hid : (Scheme.Modules.pullbackId Z.left).inv.app i.left.conormal.obj ≫
        (Scheme.Modules.pullbackId Z.left).hom.app i.left.conormal.obj =
      𝟙 i.left.conormal.obj := by
      rw [← NatTrans.comp_app, Iso.inv_hom_id]
      rfl
    rw [hid]
    exact hunit
  -- The pasting identity relating the specialized conormal at `t` to `ca`.
  have hEqT : bigJFixedSpecializedConormalMap i hz t ≫
        (Scheme.Modules.pullbackId Z.left).inv.app i.left.conormal.obj ≫
        conormalSquareMap cb =
      conormalSquareMap ca := by
    obtain ⟨sq_q, sq_a, -, -⟩ := equivariantActionSquares (G := (T₀).X) i
    haveI : IsClosedImmersion ((T₀).X ◁ i).left :=
      MorphismProperty.of_isPullback sq_q.flip inferInstance
    let σZ : Z ⟶ (T₀).X ⊗ Z := (λ_ Z).inv ≫ (t ▷ Z)
    let σW : W ⟶ (T₀).X ⊗ W := (λ_ W).inv ≫ (t ▷ W)
    have hσnat : i ≫ σW = σZ ≫ ((T₀).X ◁ i) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [σZ, σW]
    have hσWlift : σW = CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit W ≫ t) (𝟙 W) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [σW]
    have hσWa : σW.left ≫ (ModObj.smul (M := (T₀).X) (X := W)).left =
        ((SemiCartesianMonoidalCategory.toUnit W ≫ t) • (𝟙 W)).left := by
      have h : σW ≫ ModObj.smul (M := (T₀).X) (X := W) =
          ((SemiCartesianMonoidalCategory.toUnit W ≫ t) • (𝟙 W)) :=
        congrArg (· ≫ ModObj.smul (M := (T₀).X) (X := W)) hσWlift
      exact congrArg Over.Hom.left h
    have hσWq : σW.left ≫ (snd (T₀).X W).left = 𝟙 W.left :=
      congrArg Over.Hom.left (by simp [σW] : σW ≫ snd (T₀).X W = 𝟙 W)
    have hσZq : σZ.left ≫ (snd (T₀).X Z).left = 𝟙 Z.left :=
      congrArg Over.Hom.left (by simp [σZ] : σZ ≫ snd (T₀).X Z = 𝟙 Z)
    have hcu : i.left ≫ σW.left = σZ.left ≫ ((T₀).X ◁ i).left :=
      congrArg Over.Hom.left hσnat
    have hc''a : i.left ≫ (σW.left ≫ (ModObj.smul (M := (T₀).X) (X := W)).left) =
        (σZ.left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) ≫ i.left := by
      rw [← Category.assoc, hcu, Category.assoc, sq_a.w, Category.assoc]
    have hc''q : i.left ≫ (σW.left ≫ (snd (T₀).X W).left) =
        (σZ.left ≫ (snd (T₀).X Z).left) ≫ i.left := by
      rw [← Category.assoc, hcu, Category.assoc, sq_q.w, Category.assoc]
    have Pa := conormalSquareMap_pasting sq_a.w hcu hc''a
    have Pq := conormalSquareMap_pasting sq_q.w hcu hc''q
    have hca' : conormalSquareMap ca =
        (Scheme.Modules.pullbackCongr (hz t).symm).hom.app i.left.conormal.obj ≫
          conormalSquareMap hc''a :=
      conormalSquareMap_congr ca hc''a hσWa.symm (hz t).symm
    have hcb' : conormalSquareMap cb =
        (Scheme.Modules.pullbackCongr hσZq.symm).hom.app i.left.conormal.obj ≫
          conormalSquareMap hc''q :=
      conormalSquareMap_congr cb hc''q hσWq.symm hσZq.symm
    have hcb'' : conormalSquareMap hc''q =
        (Scheme.Modules.pullbackCongr hσZq).hom.app i.left.conormal.obj ≫
          conormalSquareMap cb := by
      rw [hcb', ← Category.assoc]
      have hcancel : (Scheme.Modules.pullbackCongr hσZq).hom.app i.left.conormal.obj ≫
          (Scheme.Modules.pullbackCongr hσZq.symm).hom.app i.left.conormal.obj =
        𝟙 ((Scheme.Modules.pullback (σZ.left ≫ (snd (T₀).X Z).left)).obj
          i.left.conormal.obj) := by
        show (Scheme.Modules.pullbackCongr hσZq).hom.app i.left.conormal.obj ≫
            (Scheme.Modules.pullbackCongr hσZq).inv.app i.left.conormal.obj =
          𝟙 ((Scheme.Modules.pullback (σZ.left ≫ (snd (T₀).X Z).left)).obj
            i.left.conormal.obj)
        rw [← NatTrans.comp_app, Iso.hom_inv_id]
        rfl
      rw [hcancel, Category.id_comp]
    have hmap : (Scheme.Modules.pullback σZ.left).map
          (equivariantConormalPullbackIso (G := (T₀).X) i).hom ≫
        (Scheme.Modules.pullback σZ.left).map (conormalSquareMap sq_q.w) =
      (Scheme.Modules.pullback σZ.left).map (conormalSquareMap sq_a.w) := by
      rw [← Functor.map_comp, ← conormalCartesianMap_eq_conormalSquareMap sq_q,
        ← conormalCartesianMap_eq_conormalSquareMap sq_a,
        equivariantConormalPullbackIso_hom_comp i sq_a sq_q]
    have hCAdef : bigJFixedSpecializedConormalMap i hz t =
        (Scheme.Modules.pullbackCongr (hz t).symm).hom.app i.left.conormal.obj ≫
          (Scheme.Modules.pullbackComp σZ.left
            (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app i.left.conormal.obj ≫
          (Scheme.Modules.pullback σZ.left).map
            (equivariantConormalPullbackIso (G := (T₀).X) i).hom ≫
          (Scheme.Modules.pullbackComp σZ.left (snd (T₀).X Z).left).hom.app
            i.left.conormal.obj ≫
          (Scheme.Modules.pullbackCongr hσZq).hom.app i.left.conormal.obj ≫
          (Scheme.Modules.pullbackId Z.left).hom.app i.left.conormal.obj := rfl
    have hid : (Scheme.Modules.pullbackId Z.left).hom.app i.left.conormal.obj ≫
        (Scheme.Modules.pullbackId Z.left).inv.app i.left.conormal.obj =
      𝟙 ((Scheme.Modules.pullback (𝟙 Z.left)).obj i.left.conormal.obj) := by
      rw [← NatTrans.comp_app, Iso.hom_inv_id]
      rfl
    have hinvA : (Scheme.Modules.pullbackComp σZ.left
          (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app i.left.conormal.obj ≫
        (Scheme.Modules.pullbackComp σZ.left
          (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app i.left.conormal.obj =
      𝟙 ((Scheme.Modules.pullback
        (σZ.left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left)).obj i.left.conormal.obj) := by
      rw [← NatTrans.comp_app, Iso.inv_hom_id]
      rfl
    calc bigJFixedSpecializedConormalMap i hz t ≫
          (Scheme.Modules.pullbackId Z.left).inv.app i.left.conormal.obj ≫
          conormalSquareMap cb
        = (Scheme.Modules.pullbackCongr (hz t).symm).hom.app i.left.conormal.obj ≫
            (Scheme.Modules.pullbackComp σZ.left
              (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app i.left.conormal.obj ≫
            (Scheme.Modules.pullback σZ.left).map
              (equivariantConormalPullbackIso (G := (T₀).X) i).hom ≫
            (Scheme.Modules.pullbackComp σZ.left (snd (T₀).X Z).left).hom.app
              i.left.conormal.obj ≫
            (Scheme.Modules.pullbackCongr hσZq).hom.app i.left.conormal.obj ≫
            conormalSquareMap cb := by
          rw [hCAdef]
          simp only [Category.assoc]
          rw [← Category.assoc ((Scheme.Modules.pullbackId Z.left).hom.app i.left.conormal.obj)
            ((Scheme.Modules.pullbackId Z.left).inv.app i.left.conormal.obj)
            (conormalSquareMap cb), hid, Category.id_comp]
      _ = (Scheme.Modules.pullbackCongr (hz t).symm).hom.app i.left.conormal.obj ≫
            (Scheme.Modules.pullbackComp σZ.left
              (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app i.left.conormal.obj ≫
            (Scheme.Modules.pullback σZ.left).map
              (equivariantConormalPullbackIso (G := (T₀).X) i).hom ≫
            (Scheme.Modules.pullbackComp σZ.left (snd (T₀).X Z).left).hom.app
              i.left.conormal.obj ≫
            conormalSquareMap hc''q := by
          rw [hcb'']
      _ = (Scheme.Modules.pullbackCongr (hz t).symm).hom.app i.left.conormal.obj ≫
            (Scheme.Modules.pullbackComp σZ.left
              (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app i.left.conormal.obj ≫
            (Scheme.Modules.pullback σZ.left).map
              (equivariantConormalPullbackIso (G := (T₀).X) i).hom ≫
            (Scheme.Modules.pullback σZ.left).map (conormalSquareMap sq_q.w) ≫
            conormalSquareMap hcu := by
          rw [← Pq]
      _ = (Scheme.Modules.pullbackCongr (hz t).symm).hom.app i.left.conormal.obj ≫
            (Scheme.Modules.pullbackComp σZ.left
              (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app i.left.conormal.obj ≫
            (Scheme.Modules.pullback σZ.left).map (conormalSquareMap sq_a.w) ≫
            conormalSquareMap hcu := by
          rw [← Category.assoc
            ((Scheme.Modules.pullback σZ.left).map
              (equivariantConormalPullbackIso (G := (T₀).X) i).hom)
            ((Scheme.Modules.pullback σZ.left).map (conormalSquareMap sq_q.w))
            (conormalSquareMap hcu), hmap]
      _ = (Scheme.Modules.pullbackCongr (hz t).symm).hom.app i.left.conormal.obj ≫
            (Scheme.Modules.pullbackComp σZ.left
              (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app i.left.conormal.obj ≫
            (Scheme.Modules.pullbackComp σZ.left
              (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app i.left.conormal.obj ≫
            conormalSquareMap hc''a := by
          rw [Pa]
      _ = conormalSquareMap ca := by
          rw [← Category.assoc
            ((Scheme.Modules.pullbackComp σZ.left
              (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app i.left.conormal.obj)
            ((Scheme.Modules.pullbackComp σZ.left
              (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app i.left.conormal.obj)
            (conormalSquareMap hc''a), hinvA, Category.id_comp, ← hca']
  -- Dual relation in the finite locally free category.
  have hdual : ∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      bigJFixedSpecializedNormalMapFLF i hC hz s =
        (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 Z.left) ⟨i.left.conormal.obj, hC⟩).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            (inv (bigJFixedSpecializedConormalMapFLF i hC hz s)).op := by
    intro s
    have hσq : ((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left = 𝟙 Z.left :=
      congrArg Over.Hom.left (show ((λ_ Z).inv ≫ (s ▷ Z)) ≫ snd (T₀).X Z = 𝟙 Z by simp)
    have hσa' : ((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left = 𝟙 Z.left := hz s
    -- Step 1: the action-side transports and the pulled-back dual of `(ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv`.
    have step1 : (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) ≫
        (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map
          (FiniteLocallyFreeSheaf.pullbackDualIso (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩).hom ≫
        (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map
          (FiniteLocallyFreeSheaf.dualFunctor.map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv.op) =
      (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 Z.left) ⟨i.left.conormal.obj, hC⟩).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm ⟨i.left.conormal.obj, hC⟩).inv.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app ⟨i.left.conormal.obj, hC⟩).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv).op ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left
          ((FiniteLocallyFreeSheaf.pullback (snd (T₀).X Z).left).obj ⟨i.left.conormal.obj, hC⟩)).inv := by
      have hcomp := FiniteLocallyFreeSheaf.pullbackDualIso_hom_comp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩
      have hcongr := HodgeAtoms.Stack.finiteLocallyFree_pullbackDualIso_congr hσa'.symm ⟨i.left.conormal.obj, hC⟩
      have hnat := FiniteLocallyFreeSheaf.pullbackDualIso_naturality ((λ_ Z).inv ≫ (s ▷ Z)).left (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv
      have h1 : (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) ≫ (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.pullbackDualIso (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩).hom =
          (FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) ⟨i.left.conormal.obj, hC⟩).hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app ⟨i.left.conormal.obj, hC⟩).op ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (ModObj.smul (M := (T₀).X) (X := Z)).left).obj ⟨i.left.conormal.obj, hC⟩)).inv := by
        rw [← cancel_mono (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (ModObj.smul (M := (T₀).X) (X := Z)).left).obj ⟨i.left.conormal.obj, hC⟩)).hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact hcomp.symm
      have h2 : (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (ModObj.smul (M := (T₀).X) (X := Z)).left).obj ⟨i.left.conormal.obj, hC⟩)).inv ≫
          (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.dualFunctor.map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv.op) =
        FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv).op ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (snd (T₀).X Z).left).obj ⟨i.left.conormal.obj, hC⟩)).inv := by
        rw [← cancel_epi (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (ModObj.smul (M := (T₀).X) (X := Z)).left).obj ⟨i.left.conormal.obj, hC⟩)).hom,
          ← cancel_mono (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (snd (T₀).X Z).left).obj ⟨i.left.conormal.obj, hC⟩)).hom]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
          Iso.inv_hom_id, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
        exact hnat
      calc (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
            (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) ≫
            (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.pullbackDualIso (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩).hom ≫
            (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.dualFunctor.map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv.op)
          = (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
              ((FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) ⟨i.left.conormal.obj, hC⟩).hom ≫
                FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app ⟨i.left.conormal.obj, hC⟩).op ≫
                (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (ModObj.smul (M := (T₀).X) (X := Z)).left).obj ⟨i.left.conormal.obj, hC⟩)).inv) ≫
              (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.dualFunctor.map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv.op) := by
            rw [← Category.assoc ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩))
              ((FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.pullbackDualIso (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩).hom)
              ((FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.dualFunctor.map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv.op)), h1]
        _ = (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫ (FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) ⟨i.left.conormal.obj, hC⟩).hom ≫
              FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app ⟨i.left.conormal.obj, hC⟩).op ≫
              (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (ModObj.smul (M := (T₀).X) (X := Z)).left).obj ⟨i.left.conormal.obj, hC⟩)).inv ≫
              (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.dualFunctor.map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv.op) := by
            simp only [Category.assoc]
        _ = (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 Z.left) ⟨i.left.conormal.obj, hC⟩).hom ≫
              FiniteLocallyFreeSheaf.dualFunctor.map ((HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm ⟨i.left.conormal.obj, hC⟩).inv).op ≫
              FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app ⟨i.left.conormal.obj, hC⟩).op ≫
              (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (ModObj.smul (M := (T₀).X) (X := Z)).left).obj ⟨i.left.conormal.obj, hC⟩)).inv ≫
              (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.dualFunctor.map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv.op) := by
            rw [← Category.assoc ((HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom)
              ((FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (ModObj.smul (M := (T₀).X) (X := Z)).left) ⟨i.left.conormal.obj, hC⟩).hom)
              (FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app ⟨i.left.conormal.obj, hC⟩).op ≫
                (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (ModObj.smul (M := (T₀).X) (X := Z)).left).obj ⟨i.left.conormal.obj, hC⟩)).inv ≫
                (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.dualFunctor.map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv.op)), hcongr]
            simp only [Category.assoc]
        _ = (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 Z.left) ⟨i.left.conormal.obj, hC⟩).hom ≫
              FiniteLocallyFreeSheaf.dualFunctor.map ((HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm ⟨i.left.conormal.obj, hC⟩).inv).op ≫
              FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app ⟨i.left.conormal.obj, hC⟩).op ≫
              FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv).op ≫
              (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (snd (T₀).X Z).left).obj ⟨i.left.conormal.obj, hC⟩)).inv := by
            rw [h2]
    -- Step 2: the projection-side transports.
    have step2 : (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left
          ((FiniteLocallyFreeSheaf.pullback (snd (T₀).X Z).left).obj ⟨i.left.conormal.obj, hC⟩)).inv ≫
        (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map
          (FiniteLocallyFreeSheaf.pullbackDualIso (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).inv ≫
        (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) ≫
        (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
        (FiniteLocallyFreeSheaf.pullbackId Z.left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) =
      FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).inv.app ⟨i.left.conormal.obj, hC⟩).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq ⟨i.left.conormal.obj, hC⟩).inv.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackId Z.left).inv.app ⟨i.left.conormal.obj, hC⟩).op := by
      have hcomp := FiniteLocallyFreeSheaf.pullbackDualIso_hom_comp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩
      have hcongr := HodgeAtoms.Stack.finiteLocallyFree_pullbackDualIso_congr hσq ⟨i.left.conormal.obj, hC⟩
      have hid := FiniteLocallyFreeSheaf.pullbackDualIso_hom_id ⟨i.left.conormal.obj, hC⟩
      have hIso : FiniteLocallyFreeSheaf.pullbackDualIso
            (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left) ⟨i.left.conormal.obj, hC⟩ ≪≫
          FiniteLocallyFreeSheaf.dualFunctor.mapIso
            ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left
              (snd (T₀).X Z).left).app ⟨i.left.conormal.obj, hC⟩).op =
        (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left
            (snd (T₀).X Z).left).symm.app
            (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) ≪≫
          (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩) ≪≫
          FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left
            ((FiniteLocallyFreeSheaf.pullback (snd (T₀).X Z).left).obj ⟨i.left.conormal.obj, hC⟩) := by
        apply Iso.ext
        simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, Iso.app_hom,
          Iso.symm_hom]
        exact hcomp
      have h1 : (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left
            ((FiniteLocallyFreeSheaf.pullback (snd (T₀).X Z).left).obj ⟨i.left.conormal.obj, hC⟩)).inv ≫
          (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map
            (FiniteLocallyFreeSheaf.pullbackDualIso (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).inv ≫
          (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).hom.app
            (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) =
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).inv.app
            ⟨i.left.conormal.obj, hC⟩).op ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso
            (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left) ⟨i.left.conormal.obj, hC⟩).inv := by
        exact congrArg Iso.inv hIso.symm
      have h2step : (FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left) ⟨i.left.conormal.obj, hC⟩).inv ≫
          (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
          (FiniteLocallyFreeSheaf.pullbackId Z.left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) =
        FiniteLocallyFreeSheaf.dualFunctor.map ((HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq ⟨i.left.conormal.obj, hC⟩).inv).op ≫
          FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackId Z.left).inv.app ⟨i.left.conormal.obj, hC⟩).op := by
        rw [← cancel_epi (FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left) ⟨i.left.conormal.obj, hC⟩).hom,
          ← Category.assoc (FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left) ⟨i.left.conormal.obj, hC⟩).hom
            (FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left) ⟨i.left.conormal.obj, hC⟩).inv
            ((HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
              (FiniteLocallyFreeSheaf.pullbackId Z.left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)),
          Iso.hom_inv_id, Category.id_comp]
        rw [← Category.assoc (FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left) ⟨i.left.conormal.obj, hC⟩).hom
          (FiniteLocallyFreeSheaf.dualFunctor.map ((HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq ⟨i.left.conormal.obj, hC⟩).inv).op)
          (FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackId Z.left).inv.app ⟨i.left.conormal.obj, hC⟩).op),
          ← hcongr, Category.assoc, hid]
      calc (FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (snd (T₀).X Z).left).obj ⟨i.left.conormal.obj, hC⟩)).inv ≫
            (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.pullbackDualIso (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).inv ≫
            (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) ≫
            (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
            (FiniteLocallyFreeSheaf.pullbackId Z.left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)
          = ((FiniteLocallyFreeSheaf.pullbackDualIso ((λ_ Z).inv ≫ (s ▷ Z)).left ((FiniteLocallyFreeSheaf.pullback (snd (T₀).X Z).left).obj ⟨i.left.conormal.obj, hC⟩)).inv ≫
              (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (FiniteLocallyFreeSheaf.pullbackDualIso (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).inv ≫
              (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)) ≫
            ((HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
              (FiniteLocallyFreeSheaf.pullbackId Z.left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)) := by
            simp only [Category.assoc]
        _ = (FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).inv.app ⟨i.left.conormal.obj, hC⟩).op ≫
              (FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left) ⟨i.left.conormal.obj, hC⟩).inv) ≫
            ((HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
              (FiniteLocallyFreeSheaf.pullbackId Z.left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)) := by
            rw [h1]
        _ = FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).inv.app ⟨i.left.conormal.obj, hC⟩).op ≫
              (FiniteLocallyFreeSheaf.pullbackDualIso (((λ_ Z).inv ≫ (s ▷ Z)).left ≫ (snd (T₀).X Z).left) ⟨i.left.conormal.obj, hC⟩).inv ≫
              (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
              (FiniteLocallyFreeSheaf.pullbackId Z.left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) := by
            simp only [Category.assoc]
        _ = FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).inv.app ⟨i.left.conormal.obj, hC⟩).op ≫
              FiniteLocallyFreeSheaf.dualFunctor.map ((HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq ⟨i.left.conormal.obj, hC⟩).inv).op ≫
              FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackId Z.left).inv.app ⟨i.left.conormal.obj, hC⟩).op := by
            rw [h2step]
    have hNAdef : bigJFixedSpecializedNormalMapFLF i hC hz s =
        (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
          (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).inv.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) ≫
          (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map
            (equivariantNormalPullbackIso (G := (T₀).X) i hC).hom ≫
          (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) ≫
          (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).hom ≫
          (FiniteLocallyFreeSheaf.pullbackId Z.left).hom.app (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩) := rfl
    have hNormalIso : (equivariantNormalPullbackIso (G := (T₀).X) i hC).hom =
        (FiniteLocallyFreeSheaf.pullbackDualIso (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv.op ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).inv := by
      have h := equivariantNormalPullbackIso_eq (G := (T₀).X) i hC
      rw [h]
      rfl
    have hinvCA : inv (bigJFixedSpecializedConormalMapFLF i hC hz s) =
        (FiniteLocallyFreeSheaf.pullbackId Z.left).inv.app ⟨i.left.conormal.obj, hC⟩ ≫
          (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσq ⟨i.left.conormal.obj, hC⟩).inv ≫
          (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (snd (T₀).X Z).left).inv.app ⟨i.left.conormal.obj, hC⟩ ≫
          (FiniteLocallyFreeSheaf.pullback ((λ_ Z).inv ≫ (s ▷ Z)).left).map (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left ⟨i.left.conormal.obj, hC⟩) ≪≫ equivariantConormalPullbackIso (G := (T₀).X) i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left ⟨i.left.conormal.obj, hC⟩).symm)).inv ≫
          (FiniteLocallyFreeSheaf.pullbackComp ((λ_ Z).inv ≫ (s ▷ Z)).left (ModObj.smul (M := (T₀).X) (X := Z)).left).hom.app ⟨i.left.conormal.obj, hC⟩ ≫
          (HodgeAtoms.Stack.finiteLocallyFreePullbackCongr hσa'.symm ⟨i.left.conormal.obj, hC⟩).inv := by
      unfold bigJFixedSpecializedConormalMapFLF
      simp only [IsIso.inv_comp, ← Functor.map_inv, IsIso.Iso.inv_hom, NatIso.inv_inv_app, NatIso.inv_hom_app, Category.assoc]
    rw [hNAdef, hNormalIso]
    simp only [Functor.map_comp]
    rw [hinvCA]
    simp only [op_comp, Functor.map_comp]
    simp only [← Category.assoc] at step1 ⊢
    rw [step1]
    simp only [Category.assoc] at step2 ⊢
    rw [step2]
  -- The finite locally free specialized conormal difference is an isomorphism.
  have hL1 : ∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      (Scheme.Modules.isFiniteLocallyFree Z.left).ι.map (bigJFixedSpecializedConormalMapFLF i hC hz s) =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 Z.left) ⟨i.left.conormal.obj, hC⟩) ≫ bigJFixedSpecializedConormalMap i hz s := by
    intro s
    simp [bigJFixedSpecializedConormalMapFLF, bigJFixedSpecializedConormalMap,
      HodgeAtoms.Stack.finiteLocallyFreePullbackCongr]
    simp only [← Category.assoc, eqToHom_map, eqToHom_trans, eqToHom_refl, Iso.symm_hom,
      eqToIso.inv, Category.id_comp, Category.comp_id]
  letI : ModObj (T₀).X (Over.mk Z.hom) := inferInstanceAs (ModObj (T₀).X Z)
  letI : ModObj (T₀).X (Over.mk W.hom) := inferInstanceAs (ModObj (T₀).X W)
  have hL : (equivariantNormalLinearization (G := (T₀).X)
        (i : Over.mk Z.hom ⟶ Over.mk W.hom) hC).pullbackIso.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (ModObj.smul (M := (T₀).X) (X := Z)).left (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)).symm ≫
        (equivariantNormalPullbackIso (G := (T₀).X) i hC).hom.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (snd (T₀).X Z).left (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)) := by
    have hLiso := equivariantNormalLinearization_pullbackIso (G := (T₀).X)
      (i : Over.mk Z.hom ⟶ Over.mk W.hom) hC
    rw [hLiso]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom, eqToIso.inv, ObjectProperty.ι_map]
  have hL2 : ∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      (Scheme.Modules.isFiniteLocallyFree Z.left).ι.map (bigJFixedSpecializedNormalMapFLF i hC hz s) =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 Z.left) (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)) ≫ bigJFixedSpecializedNormalMap i hC hz s := by
    intro s
    simp [bigJFixedSpecializedNormalMapFLF, bigJFixedSpecializedNormalMap, hL,
      HodgeAtoms.Stack.finiteLocallyFreePullbackCongr]
    simp only [← Category.assoc, eqToHom_map, eqToHom_trans, eqToHom_refl, Iso.symm_hom,
      eqToIso.inv, Category.id_comp, Category.comp_id]
  have hCAflf_iso : IsIso (bigJFixedSpecializedConormalMapFLF i hC hz t - bigJFixedSpecializedConormalMapFLF i hC hz η[(T₀).X]) := by
    have hdiff : bigJFixedSpecializedNormalMapFLF i hC hz t - bigJFixedSpecializedNormalMapFLF i hC hz η[(T₀).X] =
        (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 Z.left) ⟨i.left.conormal.obj, hC⟩).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (inv (bigJFixedSpecializedConormalMapFLF i hC hz η[(T₀).X])).op ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (bigJFixedSpecializedConormalMapFLF i hC hz η[(T₀).X] - bigJFixedSpecializedConormalMapFLF i hC hz t).op ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (inv (bigJFixedSpecializedConormalMapFLF i hC hz t)).op := by
      have hdual_sub : ∀ {E F : FiniteLocallyFreeSheaf Z.left} (f g : E ⟶ F),
          FiniteLocallyFreeSheaf.dualFunctor.map (f - g).op =
            FiniteLocallyFreeSheaf.dualFunctor.map f.op -
              FiniteLocallyFreeSheaf.dualFunctor.map g.op := by
        intro E F f g
        have hpre_neg : (MonoidalClosed.pre (-g.hom)).app (𝟙_ Z.left.Modules) =
            -((MonoidalClosed.pre g.hom).app (𝟙_ Z.left.Modules)) := by
          have h := pre_add_app_unit g.hom (-g.hom)
          rw [add_neg_cancel] at h
          have h0 : (MonoidalClosed.pre (0 : E.obj ⟶ F.obj)).app
              (𝟙_ Z.left.Modules) = 0 := by
            simp [MonoidalClosed.pre]
          rw [h0] at h
          exact eq_neg_of_add_eq_zero_right h.symm
        have key : (MonoidalClosed.pre (f - g).hom).app (𝟙_ Z.left.Modules) =
            (MonoidalClosed.pre f.hom).app (𝟙_ Z.left.Modules) -
              (MonoidalClosed.pre g.hom).app (𝟙_ Z.left.Modules) := by
          rw [ObjectProperty.sub_hom, sub_eq_add_neg, pre_add_app_unit, hpre_neg,
            ← sub_eq_add_neg]
        apply ObjectProperty.hom_ext
        rw [ObjectProperty.sub_hom, FiniteLocallyFreeSheaf.dualFunctor_map_hom,
          FiniteLocallyFreeSheaf.dualFunctor_map_hom,
          FiniteLocallyFreeSheaf.dualFunctor_map_hom]
        exact key
      rw [hdual t, hdual η[(T₀).X], ← Preadditive.comp_sub]
      congr 1
      rw [← hdual_sub, ← Functor.map_comp, ← Functor.map_comp,
        ← op_comp, ← op_comp]
      congr 1
      rw [Preadditive.comp_sub, Preadditive.sub_comp]
      simp only [Category.assoc, IsIso.inv_hom_id, IsIso.hom_inv_id,
        IsIso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc, Category.id_comp,
        Category.comp_id]
    haveI hNAiso : IsIso (bigJFixedSpecializedNormalMapFLF i hC hz t - bigJFixedSpecializedNormalMapFLF i hC hz η[(T₀).X]) := by
      have h1 : (Scheme.Modules.isFiniteLocallyFree Z.left).ι.map
          (bigJFixedSpecializedNormalMapFLF i hC hz t - bigJFixedSpecializedNormalMapFLF i hC hz η[(T₀).X]) =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 Z.left) (FiniteLocallyFreeSheaf.dual ⟨i.left.conormal.obj, hC⟩)) ≫ (bigJFixedSpecializedNormalMap i hC hz t - bigJFixedSpecializedNormalMap i hC hz η[(T₀).X]) := by
        rw [Functor.map_sub, hL2, hL2, ← Preadditive.comp_sub]
      haveI := hN
      haveI : IsIso ((Scheme.Modules.isFiniteLocallyFree Z.left).ι.map
          (bigJFixedSpecializedNormalMapFLF i hC hz t - bigJFixedSpecializedNormalMapFLF i hC hz η[(T₀).X])) := h1.symm ▸ inferInstance
      exact isIso_of_reflects_iso _ (Scheme.Modules.isFiniteLocallyFree Z.left).ι
    haveI hdualiso : IsIso (FiniteLocallyFreeSheaf.dualFunctor.map (bigJFixedSpecializedConormalMapFLF i hC hz η[(T₀).X] - bigJFixedSpecializedConormalMapFLF i hC hz t).op) := by
      rw [hdiff] at hNAiso
      haveI := IsIso.of_isIso_comp_left
        (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 Z.left) ⟨i.left.conormal.obj, hC⟩).hom
        (FiniteLocallyFreeSheaf.dualFunctor.map (inv (bigJFixedSpecializedConormalMapFLF i hC hz η[(T₀).X])).op ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (bigJFixedSpecializedConormalMapFLF i hC hz η[(T₀).X] - bigJFixedSpecializedConormalMapFLF i hC hz t).op ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (inv (bigJFixedSpecializedConormalMapFLF i hC hz t)).op)
      haveI : IsIso (FiniteLocallyFreeSheaf.dualFunctor.map
          (bigJFixedSpecializedConormalMapFLF i hC hz η[(T₀).X] -
            bigJFixedSpecializedConormalMapFLF i hC hz t).op ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            (inv (bigJFixedSpecializedConormalMapFLF i hC hz t)).op) :=
        IsIso.of_isIso_comp_left (FiniteLocallyFreeSheaf.dualFunctor.map
          (inv (bigJFixedSpecializedConormalMapFLF i hC hz η[(T₀).X])).op) _
      exact IsIso.of_isIso_comp_right
        (FiniteLocallyFreeSheaf.dualFunctor.map
          (bigJFixedSpecializedConormalMapFLF i hC hz η[(T₀).X] -
            bigJFixedSpecializedConormalMapFLF i hC hz t).op)
        (FiniteLocallyFreeSheaf.dualFunctor.map
          (inv (bigJFixedSpecializedConormalMapFLF i hC hz t)).op)
    have hCAηt : IsIso (bigJFixedSpecializedConormalMapFLF i hC hz η[(T₀).X] - bigJFixedSpecializedConormalMapFLF i hC hz t) := by
      haveI : IsIso ((FiniteLocallyFreeSheaf.dualEquiv (X := Z.left)).functor.map
          (bigJFixedSpecializedConormalMapFLF i hC hz η[(T₀).X] - bigJFixedSpecializedConormalMapFLF i hC hz t)) := by
        rw [FiniteLocallyFreeSheaf.dualEquiv_functor]
        exact (isIso_op_iff _).mpr hdualiso
      exact isIso_of_reflects_iso _ (FiniteLocallyFreeSheaf.dualEquiv (X := Z.left)).functor
    haveI := hCAηt
    have hneg : IsIso (-(bigJFixedSpecializedConormalMapFLF i hC hz η[(T₀).X] -
        bigJFixedSpecializedConormalMapFLF i hC hz t)) :=
      ⟨⟨-(inv (bigJFixedSpecializedConormalMapFLF i hC hz η[(T₀).X] -
          bigJFixedSpecializedConormalMapFLF i hC hz t)),
        by simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, IsIso.hom_inv_id],
        by simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, IsIso.inv_hom_id]⟩⟩
    rwa [neg_sub] at hneg
  have hCA_iso : IsIso (bigJFixedSpecializedConormalMap i hz t - bigJFixedSpecializedConormalMap i hz η[(T₀).X]) := by
    haveI := hCAflf_iso
    have h1 : (Scheme.Modules.isFiniteLocallyFree Z.left).ι.map
        (bigJFixedSpecializedConormalMapFLF i hC hz t - bigJFixedSpecializedConormalMapFLF i hC hz η[(T₀).X]) =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 Z.left) ⟨i.left.conormal.obj, hC⟩) ≫ (bigJFixedSpecializedConormalMap i hz t - bigJFixedSpecializedConormalMap i hz η[(T₀).X]) := by
      rw [Functor.map_sub, hL1, hL1, ← Preadditive.comp_sub]
    haveI : IsIso (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 Z.left) ⟨i.left.conormal.obj, hC⟩) ≫
        (bigJFixedSpecializedConormalMap i hz t - bigJFixedSpecializedConormalMap i hz η[(T₀).X])) := h1.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_left
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 Z.left) ⟨i.left.conormal.obj, hC⟩))
      (bigJFixedSpecializedConormalMap i hz t - bigJFixedSpecializedConormalMap i hz η[(T₀).X])
  have h2 : bigJFixedSpecializedConormalMap i hz η[(T₀).X] ≫
        (Scheme.Modules.pullbackId Z.left).inv.app i.left.conormal.obj ≫
        conormalSquareMap cb =
      conormalSquareMap cb := by
    rw [hCAη, ← Category.assoc]
    have hid : (Scheme.Modules.pullbackId Z.left).hom.app i.left.conormal.obj ≫
        (Scheme.Modules.pullbackId Z.left).inv.app i.left.conormal.obj =
      𝟙 ((Scheme.Modules.pullback (𝟙 Z.left)).obj i.left.conormal.obj) := by
      rw [← NatTrans.comp_app, Iso.hom_inv_id]
      rfl
    rw [hid, Category.id_comp]
  have hdiff : conormalSquareMap ca - conormalSquareMap cb =
      (bigJFixedSpecializedConormalMap i hz t -
        bigJFixedSpecializedConormalMap i hz η[(T₀).X]) ≫
        (Scheme.Modules.pullbackId Z.left).inv.app i.left.conormal.obj ≫
        conormalSquareMap cb := by
    have e1 : (bigJFixedSpecializedConormalMap i hz t -
        bigJFixedSpecializedConormalMap i hz η[(T₀).X]) ≫
        (Scheme.Modules.pullbackId Z.left).inv.app i.left.conormal.obj ≫
        conormalSquareMap cb =
      bigJFixedSpecializedConormalMap i hz t ≫
          (Scheme.Modules.pullbackId Z.left).inv.app i.left.conormal.obj ≫
          conormalSquareMap cb -
        bigJFixedSpecializedConormalMap i hz η[(T₀).X] ≫
          (Scheme.Modules.pullbackId Z.left).inv.app i.left.conormal.obj ≫
          conormalSquareMap cb := by
      simp only [Preadditive.sub_comp]
    rw [e1, hEqT, h2]
  rw [hdiff]
  haveI := hCA_iso
  haveI : Epi ((bigJFixedSpecializedConormalMap i hz t -
      bigJFixedSpecializedConormalMap i hz η[(T₀).X]) ≫
      (Scheme.Modules.pullbackId Z.left).inv.app i.left.conormal.obj) :=
    IsIso.epi_of_iso _
  haveI := hcb_epi
  exact epi_comp _ _

end HodgeAtoms
