module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FpqcDescent
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For an integral closed substack `W` of a stack `X` of finite type over `B` with `W`
Deligne–Mumford, the composite of an étale presentation of the self-isomorphism space with the
projection to `h_T` is locally of finite presentation (Stacks Project, Tag 0818). -/
@[blueprint "def.stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.inertia_scheme.chart_locally_of_finite_presentation"]
theorem inertia_chart_locally_of_finite_presentation {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) (T : Scheme.{u})
    (a : StackInGroupoids.Hom (schemeStack T) W.W.toStack) (R : SpaceRep a a)
    (π : EtalePresentation R.isomSpace)
    (hDM : dmFiniteTypeProperStacks.IsDeligneMumfordStack W.W.toStack)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ R.isomToBase)) := by
  classical
  let _ := hDM
  let _ := hFT
  have pt_inj : ∀ {F : SchemePresheaf.{u}} {S : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨S⟩},
      pt F x = pt F y → x = y := by
    intro F S x y h; rcases x with ⟨⟨_⟩⟩; rcases y with ⟨⟨_⟩⟩; cases h; rfl
  have map_disc_eq : ∀ {U : Scheme.{u}} {C : Type (u + 1)} [Category.{u, u + 1} C]
      {S : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨S⟩ ⥤ C)
      {x y : (schemeStack U).toSchPseudofunctor.obj ⟨S⟩} (φ : x ⟶ y) (h : x = y),
      F.map φ = F.map (eqToHom h) := by
    intro U C _ S F x y φ h; subst h; rcases φ with ⟨⟨_⟩⟩; rfl
  have map_eqToHom_comp : ∀ {U : Scheme.{u}} {C : Type (u + 1)} [Category.{u, u + 1} C]
      {S : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨S⟩ ⥤ C)
      {x y z : (schemeStack U).toSchPseudofunctor.obj ⟨S⟩} (h₁ : x = y) (h₂ : y = z),
      F.map (eqToHom h₁) ≫ F.map (eqToHom h₂) = F.map (eqToHom (h₁.trans h₂)) := by
    intro U C _ S F x y z h₁ h₂; subst h₁; subst h₂; simp
  have map_eqToHom_refl : ∀ {U : Scheme.{u}} {C : Type (u + 1)} [Category.{u, u + 1} C]
      {S : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨S⟩ ⥤ C)
      {x : (schemeStack U).toSchPseudofunctor.obj ⟨S⟩} (h : x = x),
      F.map (eqToHom h) = 𝟙 (F.obj x) := by
    intro U C _ S F x h; simp
  have map_eqToHom_symm : ∀ {U : Scheme.{u}} {C : Type (u + 1)} [Category.{u, u + 1} C]
      {S : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨S⟩ ⥤ C)
      {x y : (schemeStack U).toSchPseudofunctor.obj ⟨S⟩} (h : x = y),
      F.map (eqToHom h) ≫ F.map (eqToHom h.symm) = 𝟙 (F.obj x) := by
    intro U C _ S F x y h; subst h; simp
  have map_disc_comp_eq : ∀ {U : Scheme.{u}} {C : Type (u + 1)} [Category.{u, u + 1} C]
      {S : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨S⟩ ⥤ C)
      {x y z : (schemeStack U).toSchPseudofunctor.obj ⟨S⟩} (φ : x ⟶ y) (ψ : y ⟶ z) (h : x = z),
      F.map φ ≫ F.map ψ = F.map (eqToHom h) := by
    intro U C _ S F x y z φ ψ h
    rw [← F.map_comp]
    exact map_disc_eq F (φ ≫ ψ) h
  -- Step 1: Smooth atlas `A` of `W` whose structure map `uB : A.U ⟶ B` is locally of finite type.
  let W_ov : StackOver B := W.W.toStackOver X
  have hW_FT : StackOver.IsFiniteType W_ov := closedSubstack_is_finite_type X W
  obtain ⟨A₀, -, hA_lft⟩ := hW_FT.exists_atlas
  let A : SmoothAtlas W.W.toStack.toSchPseudofunctor := A₀
  let uB : A.U ⟶ B := W_ov.atlasStr A₀
  have huB_lft : LocallyOfFiniteType uB := hA_lft
  have hA_str : ∀ (S : Scheme.{u}) (f : S ⟶ A.U),
      W_ov.str ((A.map.app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩) = f ≫ uB := by
    intro S f
    let idA : (schemeStack A.U).toSchPseudofunctor.obj ⟨op A.U⟩ := ⟨⟨𝟙 A.U⟩⟩
    let fA : (schemeStack A.U).toSchPseudofunctor.obj ⟨op S⟩ := ⟨⟨f⟩⟩
    have hobj : ((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj idA = fA :=
      pt_inj (Category.comp_id f)
    let e₁ := (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app idA
    let e₂ := (Cat.Hom.toNatIso (W_ov.toBase.naturality f.op.toLoc)).app
      ((A.map.app ⟨op A.U⟩).toFunctor.obj idA)
    let e₃ := (W_ov.toBase.app ⟨op S⟩).toFunctor.mapIso e₁ ≪≫ e₂
    have heq := hom_eq (yoneda.obj B) e₃.hom
    change W_ov.str ((A.map.app ⟨op S⟩).toFunctor.obj fA) = f ≫ uB
    rw [← hobj]
    exact heq
  -- Step 2: Pull back `A.map` against `a` to get a smooth surjective `q_T : V ⟶ T` and `q_U : V ⟶ A.U`.
  obtain ⟨R_AT, π_AT, hSm_AT⟩ := A.isSmooth.2.2 T a
  obtain ⟨R_AT', π_AT', hSurj_AT'⟩ := A.isSurjective.2.2 T a
  let V : Scheme.{u} := π_AT.U
  let q_T : V ⟶ T := yoneda.preimage (π_AT.a ≫ R_AT.toBase)
  let q_U : V ⟶ A.U := yoneda.preimage (π_AT.a ≫ R_AT.toSource)
  have hqT_map : yoneda.map q_T = π_AT.a ≫ R_AT.toBase := yoneda.map_preimage _
  have hqU_map : yoneda.map q_U = π_AT.a ≫ R_AT.toSource := yoneda.map_preimage _
  have hqT_sm : Smooth q_T := hSm_AT
  have hqT_surj : Surjective q_T := by
    let q_T' : π_AT'.U ⟶ T := yoneda.preimage (π_AT'.a ≫ R_AT'.toBase)
    have hqT'_map : yoneda.map q_T' = π_AT'.a ≫ R_AT'.toBase := yoneda.map_preimage _
    have hqT'_surj : Surjective q_T' := hSurj_AT'
    refine ⟨fun t₀ => ?_⟩
    obtain ⟨v', hv'⟩ := hqT'_surj.surj t₀
    let K := Spec (π_AT'.U.residueField v')
    let c' : K ⟶ π_AT'.U := π_AT'.U.fromSpecResidueField v'
    let r' : R_AT'.space.obj (op K) := π_AT'.a.app (op K) c'
    have hr'_base : R_AT'.toBase.app (op K) r' = c' ≫ q_T' := by
      have h := congrArg (fun φ : yoneda.obj π_AT'.U ⟶ yoneda.obj T => φ.app (op K) c') hqT'_map
      exact h.symm
    let cObj := (R_AT'.equiv (op K)).obj ⟨⟨r'⟩⟩
    have : (R_AT.equiv (op K)).IsEquivalence := R_AT.isEquivalence (op K)
    let r₀ := (R_AT.equiv (op K)).asEquivalence.inverse.obj cObj
    let r : R_AT.space.obj (op K) := pt R_AT.space (T := K) r₀
    have hr_base : R_AT.toBase.app (op K) r = c' ≫ q_T' := by
      have hc := (R_AT.equiv (op K)).asEquivalence.counitIso.app cObj
      exact (hom_eq (yoneda.obj T) hc.hom.snd).trans hr'_base
    let r_hom : yoneda.obj K ⟶ R_AT.space := yonedaEquiv.symm r
    have hr_comp : r_hom ≫ R_AT.toBase = yoneda.map (c' ≫ q_T') := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      change R_AT.toBase.app (op K) r = yonedaEquiv (yoneda.map (c' ≫ q_T'))
      rw [hr_base]; simp [yonedaEquiv]
    let Z := π_AT.isEtaleAtlas.relativelyRepresentable.pullback r_hom
    let fV : Z ⟶ V := yoneda.preimage (π_AT.isEtaleAtlas.relativelyRepresentable.fst r_hom)
    let fK : Z ⟶ K := π_AT.isEtaleAtlas.relativelyRepresentable.snd r_hom
    have hfK_surj : Surjective fK := π_AT.isEtaleAtlas.surjective_snd r_hom
    have hsq : yoneda.map fV ≫ π_AT.a = yoneda.map fK ≫ r_hom := by
      rw [yoneda.map_preimage]
      exact (π_AT.isEtaleAtlas.relativelyRepresentable.isPullback r_hom).w
    have hfq : fV ≫ q_T = fK ≫ c' ≫ q_T' := by
      apply yoneda.map_injective
      rw [Functor.map_comp, hqT_map, ← Category.assoc, hsq, Category.assoc, hr_comp,
        ← Functor.map_comp]
    obtain ⟨z, hz⟩ := hfK_surj.surj (default : K)
    refine ⟨fV.base z, ?_⟩
    have h1 : q_T.base (fV.base z) = (fV ≫ q_T).base z := rfl
    rw [h1, hfq]
    change q_T'.base (c'.base (fK.base z)) = t₀
    rw [hz, Scheme.fromSpecResidueField_apply, hv']
  -- Build a 2-isomorphism `μ : (schemeStackMap q_U).vcomp A.map ≅ (schemeStackMap q_T).vcomp a`.
  let A_V : (schemeStack V).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor :=
    (schemeStackMap q_U).vcomp A.map
  let a_V : (schemeStack V).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor :=
    (schemeStackMap q_T).vcomp a
  let cV := (R_AT.equiv (op V)).obj ⟨⟨π_AT.a.app (op V) (𝟙 V)⟩⟩
  have hcV_fst : cV.fst = (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨q_U⟩⟩) := by
    apply pt_inj
    have h := congrArg (fun φ : yoneda.obj V ⟶ yoneda.obj A.U => φ.app (op V) (𝟙 V)) hqU_map
    exact h.symm.trans (Category.id_comp q_U)
  have hcV_snd : cV.snd = (show ULift.{u + 1} (Discrete (V ⟶ T)) from ⟨⟨q_T⟩⟩) := by
    apply pt_inj
    have h := congrArg (fun φ : yoneda.obj V ⟶ yoneda.obj T => φ.app (op V) (𝟙 V)) hqT_map
    exact h.symm.trans (Category.id_comp q_T)
  have hAV_id : (A_V.app ⟨op V⟩).toFunctor.obj ⟨⟨𝟙 V⟩⟩ =
      (A.map.app ⟨op V⟩).toFunctor.obj ⟨⟨q_U⟩⟩ := by
    change (A.map.app ⟨op V⟩).toFunctor.obj ⟨⟨𝟙 V ≫ q_U⟩⟩ = _
    rw [Category.id_comp]
  have haV_id : (a_V.app ⟨op V⟩).toFunctor.obj ⟨⟨𝟙 V⟩⟩ =
      (a.app ⟨op V⟩).toFunctor.obj ⟨⟨q_T⟩⟩ := by
    change (a.app ⟨op V⟩).toFunctor.obj ⟨⟨𝟙 V ≫ q_T⟩⟩ = _
    rw [Category.id_comp]
  let e_V : (A_V.app ⟨op V⟩).toFunctor.obj ⟨⟨𝟙 V⟩⟩ ≅ (a_V.app ⟨op V⟩).toFunctor.obj ⟨⟨𝟙 V⟩⟩ :=
    eqToIso hAV_id ≪≫ (A.map.app ⟨op V⟩).toFunctor.mapIso (eqToIso hcV_fst).symm ≪≫
      cV.iso ≪≫ (a.app ⟨op V⟩).toFunctor.mapIso (eqToIso hcV_snd) ≪≫ (eqToIso haV_id).symm
  let μ : A_V ≅ a_V :=
    (StackInGroupoids.yonedaEquiv V W.W.toStack).fullyFaithfulFunctor.preimageIso e_V
  let μIso' (S : Scheme.{u}) (v : S ⟶ V) :
      (A.map.app ⟨op S⟩).toFunctor.obj ⟨⟨v ≫ q_U⟩⟩ ≅
        (a.app ⟨op S⟩).toFunctor.obj ⟨⟨v ≫ q_T⟩⟩ :=
    { hom := (Cat.Hom₂.toNatTrans (μ.hom.as.app ⟨op S⟩)).app ⟨⟨v⟩⟩
      inv := (Cat.Hom₂.toNatTrans (μ.inv.as.app ⟨op S⟩)).app ⟨⟨v⟩⟩
      hom_inv_id := by
        have h := congrArg (fun τ : A_V ⟶ A_V => (Cat.Hom₂.toNatTrans (τ.as.app ⟨op S⟩)).app ⟨⟨v⟩⟩)
          μ.hom_inv_id
        exact h
      inv_hom_id := by
        have h := congrArg (fun τ : a_V ⟶ a_V => (Cat.Hom₂.toNatTrans (τ.as.app ⟨op S⟩)).app ⟨⟨v⟩⟩)
          μ.inv_hom_id
        exact h }
  -- Step 3: Self-2-fibre-product `R_AA` of `A.map`, and `(e₁, e₂) : E ⟶ A.U ×_B A.U` is lfp (Stacks 0818 / 02FV).
  obtain ⟨R_AA, π_AA, hSm_AA⟩ := A.isSmooth.2.2 A.U A.map
  let E : Scheme.{u} := π_AA.U
  let e₁ : E ⟶ A.U := yoneda.preimage (π_AA.a ≫ R_AA.toSource)
  let e₂ : E ⟶ A.U := yoneda.preimage (π_AA.a ≫ R_AA.toBase)
  have he₁_map : yoneda.map e₁ = π_AA.a ≫ R_AA.toSource := yoneda.map_preimage _
  have he₂_map : yoneda.map e₂ = π_AA.a ≫ R_AA.toBase := yoneda.map_preimage _
  have he₂_sm : Smooth e₂ := hSm_AA
  have he₂_lfp : LocallyOfFinitePresentation e₂ := inferInstance
  have hRAA_str : ∀ (S : Scheme.{u}) (r : R_AA.space.obj (op S)),
      R_AA.toSource.app (op S) r ≫ uB = R_AA.toBase.app (op S) r ≫ uB := by
    intro S r
    let c := (R_AA.equiv (op S)).obj ⟨⟨r⟩⟩
    have hc1 : (⟨⟨R_AA.toSource.app (op S) r⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj ⟨op S⟩) =
        c.fst := pt_inj rfl
    have hc2 : (⟨⟨R_AA.toBase.app (op S) r⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj ⟨op S⟩) =
        c.snd := pt_inj rfl
    let eW := (A.map.app ⟨op S⟩).toFunctor.mapIso (eqToIso hc1) ≪≫ c.iso ≪≫
      (A.map.app ⟨op S⟩).toFunctor.mapIso (eqToIso hc2).symm
    have hB := hom_eq (yoneda.obj B) ((W_ov.toBase.app ⟨op S⟩).toFunctor.map eW.hom)
    rw [← hA_str S (R_AA.toSource.app (op S) r), ← hA_str S (R_AA.toBase.app (op S) r)]
    exact hB
  let UU : Scheme.{u} := pullback uB uB
  let R_AA_to_UU : R_AA.space ⟶ yoneda.obj UU :=
    { app := fun S => TypeCat.ofHom fun r =>
        pullback.lift (R_AA.toSource.app S r) (R_AA.toBase.app S r) (hRAA_str S.unop r)
      naturality := fun {S₁ S₂} f => by
        ext r
        apply pullback.hom_ext
        · have h1 := congrArg (fun φ => φ r) (R_AA.toSource.naturality f)
          simp [Category.assoc]
        · have h2 := congrArg (fun φ => φ r) (R_AA.toBase.naturality f)
          simp [Category.assoc] }
  have hRAA_fst : R_AA_to_UU ≫ yoneda.map (pullback.fst uB uB) = R_AA.toSource := by
    ext S r; exact pullback.lift_fst _ _ _
  have hRAA_snd : R_AA_to_UU ≫ yoneda.map (pullback.snd uB uB) = R_AA.toBase := by
    ext S r; exact pullback.lift_snd _ _ _
  let e₁₂ : E ⟶ UU := yoneda.preimage (π_AA.a ≫ R_AA_to_UU)
  have he₁₂_map : yoneda.map e₁₂ = π_AA.a ≫ R_AA_to_UU := yoneda.map_preimage _
  have he₁₂_snd : e₁₂ ≫ pullback.snd uB uB = e₂ := by
    apply yoneda.map_injective
    rw [Functor.map_comp, he₁₂_map, Category.assoc, hRAA_snd, he₂_map]
  have he₁₂_lfp : LocallyOfFinitePresentation e₁₂ := by
    have : LocallyOfFinitePresentation (e₁₂ ≫ pullback.snd uB uB) := by
      rw [he₁₂_snd]; exact he₂_lfp
    have : LocallyOfFiniteType uB := huB_lft
    have : LocallyOfFiniteType (pullback.snd uB uB) := inferInstance
    exact locallyOfFinitePresentation_of_comp e₁₂ (pullback.snd uB uB)
  -- Step 4: Pull back `e₁₂` along `(q_U, q_U) : V ⟶ UU`.
  let q_UU : V ⟶ UU := pullback.lift q_U q_U rfl
  let E_V : Scheme.{u} := pullback e₁₂ q_UU
  let p_V : E_V ⟶ V := pullback.snd e₁₂ q_UU
  have hpV_lfp : LocallyOfFinitePresentation p_V := by
    have : LocallyOfFinitePresentation e₁₂ := he₁₂_lfp
    dsimp [p_V]; infer_instance
  -- Step 5: Presheaf isomorphism `F_V := R.isomSpace ×_T V ≅ R_AA.space ×_{UU} V =: G_V` over `V`.
  let F_V : SchemePresheaf.{u} := pullback R.isomToBase (yoneda.map q_T)
  let G_V : SchemePresheaf.{u} := pullback R_AA_to_UU (yoneda.map q_UU)
  have hR_uniq : ∀ {S : Scheme.{u}} {x₁ x₂ : R.space.obj (op S)},
      Nonempty ((R.equiv (op S)).obj ⟨⟨x₁⟩⟩ ≅ (R.equiv (op S)).obj ⟨⟨x₂⟩⟩) → x₁ = x₂ := by
    intro S x₁ x₂ ⟨e⟩
    have := R.isEquivalence (op S)
    exact hom_eq R.space ((R.equiv (op S)).preimage e.hom)
  have hRAA_uniq : ∀ {S : Scheme.{u}} {x₁ x₂ : R_AA.space.obj (op S)},
      Nonempty ((R_AA.equiv (op S)).obj ⟨⟨x₁⟩⟩ ≅ (R_AA.equiv (op S)).obj ⟨⟨x₂⟩⟩) → x₁ = x₂ := by
    intro S x₁ x₂ ⟨e⟩
    have := R_AA.isEquivalence (op S)
    exact hom_eq R_AA.space ((R_AA.equiv (op S)).preimage e.hom)
  have hFV_eval : ∀ (S : Scheme.{u}) (z : F_V.obj (op S)),
      R.isomToBase.app (op S) ((pullback.fst R.isomToBase (yoneda.map q_T)).app (op S) z) =
        ((pullback.snd R.isomToBase (yoneda.map q_T)).app (op S) z) ≫ q_T := by
    intro S z
    exact congrArg (fun φ : F_V ⟶ yoneda.obj T => φ.app (op S) z)
      (pullback.condition (f := R.isomToBase) (g := yoneda.map q_T))
  have hGV_eval : ∀ (S : Scheme.{u}) (z : G_V.obj (op S)),
      R_AA.toSource.app (op S) ((pullback.fst R_AA_to_UU (yoneda.map q_UU)).app (op S) z) =
        ((pullback.snd R_AA_to_UU (yoneda.map q_UU)).app (op S) z) ≫ q_U ∧
      R_AA.toBase.app (op S) ((pullback.fst R_AA_to_UU (yoneda.map q_UU)).app (op S) z) =
        ((pullback.snd R_AA_to_UU (yoneda.map q_UU)).app (op S) z) ≫ q_U := by
    intro S z
    have hcond := congrArg (fun φ : G_V ⟶ yoneda.obj UU => φ.app (op S) z)
      (pullback.condition (f := R_AA_to_UU) (g := yoneda.map q_UU))
    constructor
    · have h1 := congrArg (· ≫ pullback.fst uB uB) hcond
      have hf := congrArg (fun φ : R_AA.space ⟶ yoneda.obj A.U =>
        φ.app (op S) ((pullback.fst R_AA_to_UU (yoneda.map q_UU)).app (op S) z)) hRAA_fst
      rw [← hf]
      simpa [q_UU, Category.assoc] using h1
    · have h2 := congrArg (· ≫ pullback.snd uB uB) hcond
      have hs := congrArg (fun φ : R_AA.space ⟶ yoneda.obj A.U =>
        φ.app (op S) ((pullback.fst R_AA_to_UU (yoneda.map q_UU)).app (op S) z)) hRAA_snd
      rw [← hs]
      simpa [q_UU, Category.assoc] using h2
  -- Map `F_V ⟶ R_AA.space` pointwise via conjugation by `μIso'`.
  let toRAAObj (S : Scheme.{u}) (z : F_V.obj (op S)) : R_AA.space.obj (op S) :=
    let r := (pullback.fst R.isomToBase (yoneda.map q_T)).app (op S) z
    let v : S ⟶ V := (pullback.snd R.isomToBase (yoneda.map q_T)).app (op S) z
    let c := (R.equiv (op S)).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app (op S) r⟩⟩
    have hsrc : c.fst = (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨v ≫ q_T⟩⟩) := by
      apply pt_inj
      have heq := congrArg (fun φ : R.isomSpace ⟶ yoneda.obj T => φ.app (op S) r)
        (equalizer.condition R.toSource R.toBase)
      exact heq.trans (hFV_eval S z)
    have hsnd : c.snd = (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨v ≫ q_T⟩⟩) :=
      pt_inj (hFV_eval S z)
    let α : (a.app ⟨op S⟩).toFunctor.obj ⟨⟨v ≫ q_T⟩⟩ ≅
        (a.app ⟨op S⟩).toFunctor.obj ⟨⟨v ≫ q_T⟩⟩ :=
      (a.app ⟨op S⟩).toFunctor.mapIso (eqToIso hsrc).symm ≪≫ c.iso ≪≫
        (a.app ⟨op S⟩).toFunctor.mapIso (eqToIso hsnd)
    let β : (A.map.app ⟨op S⟩).toFunctor.obj ⟨⟨v ≫ q_U⟩⟩ ≅
        (A.map.app ⟨op S⟩).toFunctor.obj ⟨⟨v ≫ q_U⟩⟩ :=
      μIso' S v ≪≫ α ≪≫ (μIso' S v).symm
    let c' : CategoricalPullback (A.map.app ⟨op S⟩).toFunctor (A.map.app ⟨op S⟩).toFunctor :=
      ⟨⟨⟨v ≫ q_U⟩⟩, ⟨⟨v ≫ q_U⟩⟩, β⟩
    have := R_AA.isEquivalence (op S)
    pt R_AA.space (T := S) ((R_AA.equiv (op S)).asEquivalence.inverse.obj c')
  have htoRAA_equiv : ∀ (S : Scheme.{u}) (z : F_V.obj (op S)),
      let r := (pullback.fst R.isomToBase (yoneda.map q_T)).app (op S) z
      let v : S ⟶ V := (pullback.snd R.isomToBase (yoneda.map q_T)).app (op S) z
      let c := (R.equiv (op S)).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app (op S) r⟩⟩
      let hsrc : c.fst = ⟨⟨v ≫ q_T⟩⟩ := pt_inj ((congrArg (fun φ : R.isomSpace ⟶ yoneda.obj T =>
        φ.app (op S) r) (equalizer.condition R.toSource R.toBase)).trans (hFV_eval S z))
      let hsnd : c.snd = ⟨⟨v ≫ q_T⟩⟩ := pt_inj (hFV_eval S z)
      let α := (a.app ⟨op S⟩).toFunctor.mapIso (eqToIso hsrc).symm ≪≫ c.iso ≪≫
        (a.app ⟨op S⟩).toFunctor.mapIso (eqToIso hsnd)
      Nonempty ((R_AA.equiv (op S)).obj ⟨⟨toRAAObj S z⟩⟩ ≅
        (⟨⟨⟨v ≫ q_U⟩⟩, ⟨⟨v ≫ q_U⟩⟩, μIso' S v ≪≫ α ≪≫ (μIso' S v).symm⟩ :
          CategoricalPullback (A.map.app ⟨op S⟩).toFunctor (A.map.app ⟨op S⟩).toFunctor)) := by
    intro S z
    have := R_AA.isEquivalence (op S)
    exact ⟨(R_AA.equiv (op S)).mapIso (eqToIso (pt_inj rfl)) ≪≫
      (R_AA.equiv (op S)).asEquivalence.counitIso.app _⟩
  have htoRAA_UU : ∀ (S : Scheme.{u}) (z : F_V.obj (op S)),
      R_AA_to_UU.app (op S) (toRAAObj S z) =
        ((pullback.snd R.isomToBase (yoneda.map q_T)).app (op S) z) ≫ q_UU := by
    intro S z
    obtain ⟨e⟩ := htoRAA_equiv S z
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst uB uB = _
      rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
      exact hom_eq (yoneda.obj A.U) e.hom.fst
    · change pullback.lift _ _ _ ≫ pullback.snd uB uB = _
      rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
      exact hom_eq (yoneda.obj A.U) e.hom.snd
  -- Naturality of `toRAAObj` uses `μ.hom.naturality`, `R.naturality`, and `R_AA.naturality`.
  have htoRAA_nat : ∀ {S₁ S₂ : Scheme.{u}} (f : S₂ ⟶ S₁) (z : F_V.obj (op S₁)),
      toRAAObj S₂ (F_V.map f.op z) = R_AA.space.map f.op (toRAAObj S₁ z) := by
    intro S₁ S₂ f z
    apply hRAA_uniq
    obtain ⟨e₂⟩ := htoRAA_equiv S₂ (F_V.map f.op z)
    obtain ⟨e₁⟩ := htoRAA_equiv S₁ z
    -- Compare both via `R_AA.naturality f.op` and `R.naturality f.op`.
    let r₁ := (pullback.fst R.isomToBase (yoneda.map q_T)).app (op S₁) z
    let v₁ : S₁ ⟶ V := (pullback.snd R.isomToBase (yoneda.map q_T)).app (op S₁) z
    let r₂ := (pullback.fst R.isomToBase (yoneda.map q_T)).app (op S₂) (F_V.map f.op z)
    let v₂ : S₂ ⟶ V := (pullback.snd R.isomToBase (yoneda.map q_T)).app (op S₂) (F_V.map f.op z)
    have hr₂ : r₂ = R.isomSpace.map f.op r₁ :=
      congrArg (fun φ => φ z) ((pullback.fst R.isomToBase (yoneda.map q_T)).naturality f.op)
    have hv₂ : v₂ = f ≫ v₁ :=
      congrArg (fun φ => φ z) ((pullback.snd R.isomToBase (yoneda.map q_T)).naturality f.op)
    have hι₂ : (equalizer.ι R.toSource R.toBase).app (op S₂) r₂ =
        R.space.map f.op ((equalizer.ι R.toSource R.toBase).app (op S₁) r₁) := by
      rw [hr₂]
      exact congrArg (fun φ => φ r₁) ((equalizer.ι R.toSource R.toBase).naturality f.op)
    let eNatRAA := (R_AA.naturality f.op).app ⟨⟨toRAAObj S₁ z⟩⟩
    let eNatR := (R.naturality f.op).app ⟨⟨(equalizer.ι R.toSource R.toBase).app (op S₁) r₁⟩⟩
    -- Pull `e₁` along `f.op` using `twoFiberProduct.map`.
    let e₁_f := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map f.op).mapIso e₁
    -- Now compare the target of `e₂` with the target of `eNatRAA ≪≫ e₁_f`!
    -- Both live in `CategoricalPullback (A.map.app ⟨op S₂⟩) (A.map.app ⟨op S₂⟩)` over `(v₂ ≫ q_U, v₂ ≫ q_U)`.
    have hvU : (⟨⟨v₂ ≫ q_U⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj ⟨op S₂⟩) =
        ((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ⟨⟨v₁ ≫ q_U⟩⟩ := by
      apply pt_inj; change v₂ ≫ q_U = f ≫ v₁ ≫ q_U; rw [hv₂, Category.assoc]
    have hvT : (⟨⟨v₂ ≫ q_T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op S₂⟩) =
        ((schemeStack T).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ⟨⟨v₁ ≫ q_T⟩⟩ := by
      apply pt_inj; change v₂ ≫ q_T = f ≫ v₁ ≫ q_T; rw [hv₂, Category.assoc]
    -- Use `eNatR`!
    let c₁ := (R.equiv (op S₁)).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app (op S₁) r₁⟩⟩
    let c₂ := (R.equiv (op S₂)).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app (op S₂) r₂⟩⟩
    have hc1_fst : c₁.fst = (⟨⟨v₁ ≫ q_T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op S₁⟩) :=
      pt_inj ((congrArg (fun φ : R.isomSpace ⟶ yoneda.obj T =>
        φ.app (op S₁) r₁) (equalizer.condition R.toSource R.toBase)).trans (hFV_eval S₁ z))
    have hc1_snd : c₁.snd = (⟨⟨v₁ ≫ q_T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op S₁⟩) :=
      pt_inj (hFV_eval S₁ z)
    have hc2_fst : c₂.fst = (⟨⟨v₂ ≫ q_T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op S₂⟩) :=
      pt_inj ((congrArg (fun φ : R.isomSpace ⟶ yoneda.obj T =>
        φ.app (op S₂) r₂) (equalizer.condition R.toSource R.toBase)).trans (hFV_eval S₂ (F_V.map f.op z)))
    have hc2_snd : c₂.snd = (⟨⟨v₂ ≫ q_T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op S₂⟩) :=
      pt_inj (hFV_eval S₂ (F_V.map f.op z))
    let eC : c₂ ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a a f.op).obj c₁ :=
      (R.equiv (op S₂)).mapIso (eqToIso (by rw [hι₂]; rfl)) ≪≫ eNatR
    -- Construct the `CategoricalPullback` iso between targets of `e₂` and `eNatRAA ≪≫ e₁_f`.
    have hcomm :
        (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map f.op).obj
            ⟨⟨⟨v₁ ≫ q_U⟩⟩, ⟨⟨v₁ ≫ q_U⟩⟩,
              μIso' S₁ v₁ ≪≫ ((a.app ⟨op S₁⟩).toFunctor.mapIso (eqToIso hc1_fst).symm ≪≫ c₁.iso ≪≫
                (a.app ⟨op S₁⟩).toFunctor.mapIso (eqToIso hc1_snd)) ≪≫ (μIso' S₁ v₁).symm⟩).iso.hom =
        (μIso' S₂ v₂ ≪≫ ((a.app ⟨op S₂⟩).toFunctor.mapIso (eqToIso hc2_fst).symm ≪≫ c₂.iso ≪≫
            (a.app ⟨op S₂⟩).toFunctor.mapIso (eqToIso hc2_snd)) ≪≫ (μIso' S₂ v₂).symm).hom ≫
          (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU) := by
      -- Unpack `μ.hom.naturality` at `⟨⟨v₁⟩⟩`:
      -- `(W.map f.op) (μ_S₁(v₁)) ≫ a_V.nat(f)(v₁) = A_V.nat(f)(v₁) ≫ μ_S₂(f ≫ v₁)`
      have hμ_sq :
          (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU) ≫
            (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_U⟩⟩ ≫
            (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).hom =
          (μIso' S₂ v₂).hom ≫
            (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT) ≫
            (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩ := by
        have h1 : (A_V.app ⟨op S₂⟩).toFunctor.map (eqToHom (by
              apply pt_inj; change v₂ = f ≫ v₁; exact hv₂ :
                (⟨⟨v₂⟩⟩ : (schemeStack V).toSchPseudofunctor.obj ⟨op S₂⟩) =
                  ((schemeStack V).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ⟨⟨v₁⟩⟩)) =
            (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU) := by
          change (A.map.app ⟨op S₂⟩).toFunctor.map _ = _
          exact map_disc_eq (A.map.app ⟨op S₂⟩).toFunctor _ hvU
        have h2 : (a_V.app ⟨op S₂⟩).toFunctor.map (eqToHom (by
              apply pt_inj; change v₂ = f ≫ v₁; exact hv₂ :
                (⟨⟨v₂⟩⟩ : (schemeStack V).toSchPseudofunctor.obj ⟨op S₂⟩) =
                  ((schemeStack V).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ⟨⟨v₁⟩⟩)) =
            (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT) := by
          change (a.app ⟨op S₂⟩).toFunctor.map _ = _
          exact map_disc_eq (a.app ⟨op S₂⟩).toFunctor _ hvT
        have hnat_v' :
            (Cat.Hom₂.toNatTrans (μ.hom.as.app ⟨op S₂⟩)).app
                (((schemeStack V).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ⟨⟨v₁⟩⟩) ≫
              (Cat.Hom.toNatIso (a_V.naturality f.op.toLoc)).hom.app ⟨⟨v₁⟩⟩ =
            (Cat.Hom.toNatIso (A_V.naturality f.op.toLoc)).hom.app ⟨⟨v₁⟩⟩ ≫
              (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).hom :=
          congrArg (fun τ => (Cat.Hom₂.toNatTrans τ).app
            (⟨⟨v₁⟩⟩ : (schemeStack V).toSchPseudofunctor.obj ⟨op S₁⟩))
            (μ.hom.as.naturality f.op.toLoc)
        -- Use naturality of `μ.hom.as.app ⟨op S₂⟩` on `eqToHom (v₂ = f ≫ v₁)`.
        have hv_eq : (⟨⟨v₂⟩⟩ : (schemeStack V).toSchPseudofunctor.obj ⟨op S₂⟩) =
            ((schemeStack V).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ⟨⟨v₁⟩⟩ :=
          pt_inj hv₂
        have hμ_v₂ : (A_V.app ⟨op S₂⟩).toFunctor.map (eqToHom hv_eq) ≫
              (Cat.Hom₂.toNatTrans (μ.hom.as.app ⟨op S₂⟩)).app
                (((schemeStack V).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ⟨⟨v₁⟩⟩) =
            (μIso' S₂ v₂).hom ≫ (a_V.app ⟨op S₂⟩).toFunctor.map (eqToHom hv_eq) :=
          (Cat.Hom₂.toNatTrans (μ.hom.as.app ⟨op S₂⟩)).naturality (eqToHom hv_eq)
        have hAssocU : (⟨⟨(f ≫ v₁) ≫ q_U⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj ⟨op S₂⟩) =
            ((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ⟨⟨v₁ ≫ q_U⟩⟩ :=
          pt_inj (Category.assoc f v₁ q_U)
        have hAssocT : (⟨⟨(f ≫ v₁) ≫ q_T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op S₂⟩) =
            ((schemeStack T).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ⟨⟨v₁ ≫ q_T⟩⟩ :=
          pt_inj (Category.assoc f v₁ q_T)
        have hAV_nat : (Cat.Hom.toNatIso (A_V.naturality f.op.toLoc)).hom.app ⟨⟨v₁⟩⟩ =
            (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hAssocU) ≫
              (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_U⟩⟩ := by
          change 𝟙 _ ≫ (A.map.app ⟨op S₂⟩).toFunctor.map
              (((schemeStackMap q_U).naturality f.op.toLoc).hom.toNatTrans.app ⟨⟨v₁⟩⟩) ≫
              𝟙 _ ≫ ((A.map.naturality f.op.toLoc).hom.toNatTrans.app ⟨⟨v₁ ≫ q_U⟩⟩) ≫ 𝟙 _ = _
          simp only [Category.id_comp]
          erw [Category.comp_id]
          exact congrArg (· ≫ (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_U⟩⟩)
            (map_disc_eq (A.map.app ⟨op S₂⟩).toFunctor _ hAssocU)
        have haV_nat : (Cat.Hom.toNatIso (a_V.naturality f.op.toLoc)).hom.app ⟨⟨v₁⟩⟩ =
            (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hAssocT) ≫
              (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩ := by
          change 𝟙 _ ≫ (a.app ⟨op S₂⟩).toFunctor.map
              (((schemeStackMap q_T).naturality f.op.toLoc).hom.toNatTrans.app ⟨⟨v₁⟩⟩) ≫
              𝟙 _ ≫ ((a.naturality f.op.toLoc).hom.toNatTrans.app ⟨⟨v₁ ≫ q_T⟩⟩) ≫ 𝟙 _ = _
          simp only [Category.id_comp]
          erw [Category.comp_id]
          exact congrArg (· ≫ (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩)
            (map_disc_eq (a.app ⟨op S₂⟩).toFunctor _ hAssocT)
        have hvU_step : (⟨⟨v₂ ≫ q_U⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj ⟨op S₂⟩) =
            ⟨⟨(f ≫ v₁) ≫ q_U⟩⟩ := pt_inj (by rw [hv₂])
        have hvT_step : (⟨⟨v₂ ≫ q_T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op S₂⟩) =
            ⟨⟨(f ≫ v₁) ≫ q_T⟩⟩ := pt_inj (by rw [hv₂])
        have h1' : (A_V.app ⟨op S₂⟩).toFunctor.map (eqToHom hv_eq) =
            (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU_step) :=
          map_disc_eq (A.map.app ⟨op S₂⟩).toFunctor _ hvU_step
        have h2' : (a_V.app ⟨op S₂⟩).toFunctor.map (eqToHom hv_eq) =
            (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT_step) :=
          map_disc_eq (a.app ⟨op S₂⟩).toFunctor _ hvT_step
        have hl : (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU_step) ≫
            (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hAssocU) =
            (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU) :=
          map_eqToHom_comp (A.map.app ⟨op S₂⟩).toFunctor hvU_step hAssocU
        have hr : (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT_step) ≫
            (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hAssocT) =
            (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT) :=
          map_eqToHom_comp (a.app ⟨op S₂⟩).toFunctor hvT_step hAssocT
        have hcomb2 := congrArg ((A_V.app ⟨op S₂⟩).toFunctor.map (eqToHom hv_eq) ≫ ·) hnat_v'
        rw [← Category.assoc, hμ_v₂, h1', h2', hAV_nat, haV_nat] at hcomb2
        have hcomb3 :
            (μIso' S₂ v₂).hom ≫
              ((a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT_step) ≫
                (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hAssocT)) ≫
              (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩ =
            ((A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU_step) ≫
              (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hAssocU)) ≫
              (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_U⟩⟩ ≫
              (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).hom := by
          calc (μIso' S₂ v₂).hom ≫
                ((a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT_step) ≫
                  (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hAssocT)) ≫
                (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩
              = ((μIso' S₂ v₂).hom ≫ (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT_step)) ≫
                (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hAssocT) ≫
                (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩ := by
                  simp only [Category.assoc]
            _ = (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU_step) ≫
                ((A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hAssocU) ≫
                  (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_U⟩⟩) ≫
                (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).hom := hcomb2
            _ = ((A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU_step) ≫
                  (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hAssocU)) ≫
                (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_U⟩⟩ ≫
                (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).hom := by
                  simp only [Category.assoc]
        rw [hl, hr] at hcomb3
        exact hcomb3.symm
      -- Also unpack `eC.hom.w`:
      have heC_w :
          (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT) ≫
            (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩ ≫
            (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              (((a.app ⟨op S₁⟩).toFunctor.mapIso (eqToIso hc1_fst).symm ≪≫ c₁.iso ≪≫
                (a.app ⟨op S₁⟩).toFunctor.mapIso (eqToIso hc1_snd)).hom) =
          (((a.app ⟨op S₂⟩).toFunctor.mapIso (eqToIso hc2_fst).symm ≪≫ c₂.iso ≪≫
              (a.app ⟨op S₂⟩).toFunctor.mapIso (eqToIso hc2_snd)).hom) ≫
            (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT) ≫
            (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩ := by
        have hw := eC.hom.w
        dsimp [TauCeti.Stack.twoFiberProduct.map, TauCeti.Stack.twoFiberProduct.mapIso] at hw
        have hn1 : (a.app ⟨op S₂⟩).toFunctor.map
              (((schemeStack T).toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToHom hc1_snd)) ≫
            (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩ =
            (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app c₁.snd ≫
              (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
                ((a.app ⟨op S₁⟩).toFunctor.map (eqToHom hc1_snd)) :=
          (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.naturality (eqToHom hc1_snd)
        have hn2 : (a.app ⟨op S₂⟩).toFunctor.map
              (((schemeStack T).toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToHom hc1_fst.symm)) ≫
            (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app c₁.fst =
            (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩ ≫
              (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
                ((a.app ⟨op S₁⟩).toFunctor.map (eqToHom hc1_fst.symm)) :=
          (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.naturality (eqToHom hc1_fst.symm)
        have hstep1 :
            (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT) ≫
              (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩ ≫
              (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
                ((a.app ⟨op S₁⟩).toFunctor.map (eqToHom hc1_fst.symm)) =
            (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hc2_fst.symm) ≫
              (a.app ⟨op S₂⟩).toFunctor.map eC.hom.fst ≫
              (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app c₁.fst := by
          erw [← hn2]
          simp only [← Category.assoc]
          have hEq := (map_disc_comp_eq (a.app ⟨op S₂⟩).toFunctor (eqToHom hvT)
              (((schemeStack T).toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToHom hc1_fst.symm))
              (hvT.trans (congrArg _ hc1_fst.symm))).trans
            (map_disc_comp_eq (a.app ⟨op S₂⟩).toFunctor (eqToHom hc2_fst.symm) eC.hom.fst
              (hvT.trans (congrArg _ hc1_fst.symm))).symm
          exact (congrArg (· ≫ (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app c₁.fst) hEq).trans
            (Category.assoc _ _ _)
        have hw' : (a.app ⟨op S₂⟩).toFunctor.map eC.hom.fst ≫
            (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app c₁.fst ≫
            (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map c₁.iso.hom =
            c₂.iso.hom ≫ (a.app ⟨op S₂⟩).toFunctor.map eC.hom.snd ≫
              (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app c₁.snd := by
          have := congrArg (· ≫ (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app c₁.snd) hw
          have hinv : (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).inv.app c₁.snd ≫
              (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app c₁.snd = 𝟙 _ :=
            (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).inv_hom_id_app c₁.snd
          simp only [Category.assoc] at this ⊢
          change (a.app ⟨op S₂⟩).toFunctor.map eC.hom.fst ≫
              (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app c₁.fst ≫
              (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map c₁.iso.hom ≫
              (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).inv.app c₁.snd ≫
              (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app c₁.snd = _ at this
          erw [hinv, Category.comp_id] at this
          exact this
        have hstep4 : (a.app ⟨op S₂⟩).toFunctor.map eC.hom.snd ≫
              (a.app ⟨op S₂⟩).toFunctor.map
                (((schemeStack T).toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToHom hc1_snd)) =
            (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hc2_snd) ≫
              (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT) :=
          (map_disc_comp_eq (a.app ⟨op S₂⟩).toFunctor eC.hom.snd
              (((schemeStack T).toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToHom hc1_snd))
              (hc2_snd.trans hvT)).trans
            (map_disc_comp_eq (a.app ⟨op S₂⟩).toFunctor (eqToHom hc2_snd) (eqToHom hvT)
              (hc2_snd.trans hvT)).symm
        simp only [Iso.trans_hom, Functor.map_comp, Category.assoc]
        calc (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT) ≫
              (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩ ≫
              (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
                ((a.app ⟨op S₁⟩).toFunctor.map (eqToHom hc1_fst.symm)) ≫
              (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map c₁.iso.hom ≫
              (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
                ((a.app ⟨op S₁⟩).toFunctor.map (eqToHom hc1_snd))
            = ((a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT) ≫
                (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩ ≫
                (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
                  ((a.app ⟨op S₁⟩).toFunctor.map (eqToHom hc1_fst.symm))) ≫
              (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map c₁.iso.hom ≫
              (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
                ((a.app ⟨op S₁⟩).toFunctor.map (eqToHom hc1_snd)) := by
              simp only [Category.assoc]
          _ = (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hc2_fst.symm) ≫
                ((a.app ⟨op S₂⟩).toFunctor.map eC.hom.fst ≫
                  (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app c₁.fst ≫
                  (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map c₁.iso.hom) ≫
                (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
                  ((a.app ⟨op S₁⟩).toFunctor.map (eqToHom hc1_snd)) := by
              erw [hstep1]; repeat erw [Category.assoc]
          _ = (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hc2_fst.symm) ≫
                c₂.iso.hom ≫
                (a.app ⟨op S₂⟩).toFunctor.map eC.hom.snd ≫
                ((Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app c₁.snd ≫
                  (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
                    ((a.app ⟨op S₁⟩).toFunctor.map (eqToHom hc1_snd))) := by
              erw [hw']; repeat erw [Category.assoc]
          _ = (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hc2_fst.symm) ≫
                c₂.iso.hom ≫
                ((a.app ⟨op S₂⟩).toFunctor.map eC.hom.snd ≫
                  (a.app ⟨op S₂⟩).toFunctor.map
                    (((schemeStack T).toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToHom hc1_snd))) ≫
                (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩ := by
              erw [← hn1]; repeat erw [Category.assoc]; rfl
          _ = (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hc2_fst.symm) ≫
                c₂.iso.hom ≫
                ((a.app ⟨op S₂⟩).toFunctor.map (eqToHom hc2_snd) ≫
                  (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT)) ≫
                (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩ := by
              rw [hstep4]
          _ = (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hc2_fst.symm) ≫
                c₂.iso.hom ≫
                (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hc2_snd) ≫
                (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT) ≫
                (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩ := by
              simp only [Category.assoc]
      -- Now combine `hμ_sq` and `heC_w` to conclude `hcomm`!
      have hU_inv : (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU) ≫
          (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU.symm) = 𝟙 _ :=
        map_eqToHom_symm (A.map.app ⟨op S₂⟩).toFunctor hvU
      have hU_cancel : (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU.symm) ≫
          (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU) = 𝟙 _ :=
        map_eqToHom_symm (A.map.app ⟨op S₂⟩).toFunctor hvU.symm
      have hT_inv : (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT.symm) ≫
          (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT) = 𝟙 _ :=
        map_eqToHom_symm (a.app ⟨op S₂⟩).toFunctor hvT.symm
      have hT_cancel : (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT) ≫
          (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT.symm) = 𝟙 _ :=
        map_eqToHom_symm (a.app ⟨op S₂⟩).toFunctor hvT
      have hA_inv : (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_U⟩⟩ ≫
          (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).inv.app ⟨⟨v₁ ≫ q_U⟩⟩ = 𝟙 _ :=
        (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).hom_inv_id_app ⟨⟨v₁ ≫ q_U⟩⟩
      have ha_inv : (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).inv.app ⟨⟨v₁ ≫ q_T⟩⟩ ≫
          (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩ = 𝟙 _ :=
        (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).inv_hom_id_app ⟨⟨v₁ ≫ q_T⟩⟩
      have ha_cancel : (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩ ≫
          (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).inv.app ⟨⟨v₁ ≫ q_T⟩⟩ = 𝟙 _ :=
        (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom_inv_id_app ⟨⟨v₁ ≫ q_T⟩⟩
      have hμ_inv :
          (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).inv ≫
            (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).inv.app ⟨⟨v₁ ≫ q_U⟩⟩ ≫
            (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU.symm) =
          (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).inv.app ⟨⟨v₁ ≫ q_T⟩⟩ ≫
            (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT.symm) ≫ (μIso' S₂ v₂).inv := by
        have h := congrArg (fun k => (μIso' S₂ v₂).inv ≫ k ≫
            (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).inv ≫
            (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).inv.app ⟨⟨v₁ ≫ q_U⟩⟩ ≫
            (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU.symm)) hμ_sq
        have h' : (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).hom ≫
            (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).inv = 𝟙 _ := by
          rw [← Functor.map_comp]
          erw [Iso.hom_inv_id]
          exact CategoryTheory.Functor.map_id _ _
        have hL1 : (μIso' S₂ v₂).inv ≫
            ((A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU) ≫
              (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_U⟩⟩ ≫
              (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).hom) ≫
            (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).inv ≫
            (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).inv.app ⟨⟨v₁ ≫ q_U⟩⟩ ≫
            (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU.symm) = (μIso' S₂ v₂).inv := by
          simp only [Category.assoc]
          rw [← Category.assoc ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).hom),
            h', Category.id_comp,
            ← Category.assoc ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_U⟩⟩),
            hA_inv, Category.id_comp]
          erw [hU_inv, Category.comp_id]
        rw [hL1] at h
        have hR1 : (μIso' S₂ v₂).inv ≫
            ((μIso' S₂ v₂).hom ≫
              (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT) ≫
              (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩) ≫
            (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).inv ≫
            (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).inv.app ⟨⟨v₁ ≫ q_U⟩⟩ ≫
            (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU.symm) =
            (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT) ≫
            (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩ ≫
            (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).inv ≫
            (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).inv.app ⟨⟨v₁ ≫ q_U⟩⟩ ≫
            (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU.symm) := by
          simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        rw [hR1] at h
        have h'' := congrArg ((Cat.Hom.toNatIso (a.naturality f.op.toLoc)).inv.app ⟨⟨v₁ ≫ q_T⟩⟩ ≫
            (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT.symm) ≫ ·) h.symm
        erw [← Category.assoc ((a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT.symm)), hT_inv,
          Category.id_comp, ← Category.assoc ((Cat.Hom.toNatIso (a.naturality f.op.toLoc)).inv.app _),
          ha_inv, Category.id_comp] at h''
        exact h''
      let α₁_hom := ((a.app ⟨op S₁⟩).toFunctor.mapIso (eqToIso hc1_fst).symm ≪≫ c₁.iso ≪≫
        (a.app ⟨op S₁⟩).toFunctor.mapIso (eqToIso hc1_snd)).hom
      let α₂_hom := ((a.app ⟨op S₂⟩).toFunctor.mapIso (eqToIso hc2_fst).symm ≪≫ c₂.iso ≪≫
        (a.app ⟨op S₂⟩).toFunctor.mapIso (eqToIso hc2_snd)).hom
      have hmap_W : (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            ((μIso' S₁ v₁).hom ≫ α₁_hom ≫ (μIso' S₁ v₁).inv) =
          (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).hom ≫
            (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map α₁_hom ≫
            (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).inv := by
        rw [Functor.map_comp, Functor.map_comp]
      change (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU) ≫
        (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_U⟩⟩ ≫
        (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          ((μIso' S₁ v₁).hom ≫ α₁_hom ≫ (μIso' S₁ v₁).inv) ≫
        (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).inv.app ⟨⟨v₁ ≫ q_U⟩⟩ =
        ((μIso' S₂ v₂).hom ≫ α₂_hom ≫ (μIso' S₂ v₂).inv) ≫
          (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU)
      rw [hmap_W]
      simp only [Category.assoc]
      calc (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU) ≫
            (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_U⟩⟩ ≫
            (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).hom ≫
            (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map α₁_hom ≫
            (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).inv ≫
            (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).inv.app ⟨⟨v₁ ≫ q_U⟩⟩
          = ((A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU) ≫
              (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_U⟩⟩ ≫
              (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).hom) ≫
            (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map α₁_hom ≫
            (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).inv ≫
            (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).inv.app ⟨⟨v₁ ≫ q_U⟩⟩ := by
              simp only [Category.assoc]
        _ = (μIso' S₂ v₂).hom ≫
            ((a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT) ≫
              (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩ ≫
              (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map α₁_hom) ≫
            (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).inv ≫
            (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).inv.app ⟨⟨v₁ ≫ q_U⟩⟩ := by
              rw [hμ_sq]; simp only [Category.assoc]
        _ = (μIso' S₂ v₂).hom ≫ α₂_hom ≫
            (a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT) ≫
            (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app ⟨⟨v₁ ≫ q_T⟩⟩ ≫
            ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (μIso' S₁ v₁).inv ≫
              (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).inv.app ⟨⟨v₁ ≫ q_U⟩⟩ ≫
              (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU.symm)) ≫
            (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU) := by
              rw [heC_w]
              simp only [Category.assoc]
              erw [hU_cancel, Category.comp_id]
        _ = (μIso' S₂ v₂).hom ≫ α₂_hom ≫ (μIso' S₂ v₂).inv ≫
              (A.map.app ⟨op S₂⟩).toFunctor.map (eqToHom hvU) := by
              rw [hμ_inv]
              simp only [Category.assoc]
              erw [← Category.assoc ((Cat.Hom.toNatIso (a.naturality f.op.toLoc)).hom.app _),
                ha_cancel, Category.id_comp,
                ← Category.assoc ((a.app ⟨op S₂⟩).toFunctor.map (eqToHom hvT)),
                hT_cancel, Category.id_comp]
    let eMid :
        (⟨⟨⟨v₂ ≫ q_U⟩⟩, ⟨⟨v₂ ≫ q_U⟩⟩,
          μIso' S₂ v₂ ≪≫ ((a.app ⟨op S₂⟩).toFunctor.mapIso (eqToIso hc2_fst).symm ≪≫ c₂.iso ≪≫
            (a.app ⟨op S₂⟩).toFunctor.mapIso (eqToIso hc2_snd)) ≪≫ (μIso' S₂ v₂).symm⟩ :
          CategoricalPullback (A.map.app ⟨op S₂⟩).toFunctor (A.map.app ⟨op S₂⟩).toFunctor) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map f.op).obj
          ⟨⟨⟨v₁ ≫ q_U⟩⟩, ⟨⟨v₁ ≫ q_U⟩⟩,
            μIso' S₁ v₁ ≪≫ ((a.app ⟨op S₁⟩).toFunctor.mapIso (eqToIso hc1_fst).symm ≪≫ c₁.iso ≪≫
              (a.app ⟨op S₁⟩).toFunctor.mapIso (eqToIso hc1_snd)) ≪≫ (μIso' S₁ v₁).symm⟩ :=
      CategoricalPullback.mkIso (eqToIso hvU) (eqToIso hvU) hcomm
    exact ⟨e₂ ≪≫ eMid ≪≫ e₁_f.symm ≪≫ eNatRAA.symm⟩
  let toRAA : F_V ⟶ R_AA.space :=
    { app := fun S => TypeCat.ofHom (toRAAObj S.unop)
      naturality := fun {S₁ S₂} f => by ext z; exact htoRAA_nat f.unop z }
  let ψ_hom : F_V ⟶ G_V :=
    pullback.lift toRAA (pullback.snd R.isomToBase (yoneda.map q_T)) (by
      ext S z; exact htoRAA_UU S.unop z)
  -- Inverse map `G_V ⟶ F_V` pointwise via inverse conjugation by `μIso'`.
  let toRObjSpec (S : Scheme.{u}) (z : G_V.obj (op S)) :
      let r' := (pullback.fst R_AA_to_UU (yoneda.map q_UU)).app (op S) z
      let v : S ⟶ V := (pullback.snd R_AA_to_UU (yoneda.map q_UU)).app (op S) z
      let c' := (R_AA.equiv (op S)).obj ⟨⟨r'⟩⟩
      let hsrc : c'.fst = (⟨⟨v ≫ q_U⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj ⟨op S⟩) :=
        pt_inj (hGV_eval S z).1
      let hsnd : c'.snd = (⟨⟨v ≫ q_U⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj ⟨op S⟩) :=
        pt_inj (hGV_eval S z).2
      let β := (A.map.app ⟨op S⟩).toFunctor.mapIso (eqToIso hsrc).symm ≪≫ c'.iso ≪≫
        (A.map.app ⟨op S⟩).toFunctor.mapIso (eqToIso hsnd)
      Σ' r : R.isomSpace.obj (op S),
        Nonempty ((R.equiv (op S)).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app (op S) r⟩⟩ ≅
          (⟨⟨⟨v ≫ q_T⟩⟩, ⟨⟨v ≫ q_T⟩⟩, (μIso' S v).symm ≪≫ β ≪≫ μIso' S v⟩ :
            CategoricalPullback (a.app ⟨op S⟩).toFunctor (a.app ⟨op S⟩).toFunctor)) := by
    let r' := (pullback.fst R_AA_to_UU (yoneda.map q_UU)).app (op S) z
    let v : S ⟶ V := (pullback.snd R_AA_to_UU (yoneda.map q_UU)).app (op S) z
    let c' := (R_AA.equiv (op S)).obj ⟨⟨r'⟩⟩
    have hsrc : c'.fst = (⟨⟨v ≫ q_U⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj ⟨op S⟩) :=
      pt_inj (hGV_eval S z).1
    have hsnd : c'.snd = (⟨⟨v ≫ q_U⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj ⟨op S⟩) :=
      pt_inj (hGV_eval S z).2
    let β := (A.map.app ⟨op S⟩).toFunctor.mapIso (eqToIso hsrc).symm ≪≫ c'.iso ≪≫
      (A.map.app ⟨op S⟩).toFunctor.mapIso (eqToIso hsnd)
    let α := (μIso' S v).symm ≪≫ β ≪≫ μIso' S v
    let c : CategoricalPullback (a.app ⟨op S⟩).toFunctor (a.app ⟨op S⟩).toFunctor :=
      ⟨⟨⟨v ≫ q_T⟩⟩, ⟨⟨v ≫ q_T⟩⟩, α⟩
    have := R.isEquivalence (op S)
    let xR : R.space.obj (op S) := pt R.space (T := S) ((R.equiv (op S)).asEquivalence.inverse.obj c)
    let iR := (R.equiv (op S)).asEquivalence.counitIso.app c
    have hxR_src : R.toSource.app (op S) xR = v ≫ q_T := hom_eq (yoneda.obj T) iR.hom.fst
    have hxR_base : R.toBase.app (op S) xR = v ≫ q_T := hom_eq (yoneda.obj T) iR.hom.snd
    let coneR : Fork (R.toSource.app (op S)) (R.toBase.app (op S)) :=
      Fork.ofι (TypeCat.ofHom (fun _ : PUnit.{u + 1} => xR)) (by
        ext _; exact hxR_src.trans hxR_base.symm)
    let hlimR := isLimitForkMapOfIsLimit ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj (op S)) _
      (equalizerIsEqualizer R.toSource R.toBase)
    let r : R.isomSpace.obj (op S) := (hlimR.lift coneR) PUnit.unit
    have hfac : (equalizer.ι R.toSource R.toBase).app (op S) r = xR :=
      congrArg (fun φ => φ PUnit.unit) (hlimR.fac coneR WalkingParallelPair.zero)
    exact ⟨r, ⟨(R.equiv (op S)).mapIso (eqToIso (by rw [hfac]; exact pt_inj rfl)) ≪≫ iR⟩⟩
  -- Prove `ψ_hom` is a bijective natural transformation (hence an isomorphism of presheaves)!
  have hψ_fst : ψ_hom ≫ pullback.fst R_AA_to_UU (yoneda.map q_UU) = toRAA := pullback.lift_fst _ _ _
  have hψ_snd_raw : ψ_hom ≫ pullback.snd R_AA_to_UU (yoneda.map q_UU) =
      pullback.snd R.isomToBase (yoneda.map q_T) := pullback.lift_snd _ _ _
  have hψ_bij : ∀ S : Scheme.{u}ᵒᵖ, Function.Bijective (ψ_hom.app S) := by
    intro S
    have hι_inj : Function.Injective ((equalizer.ι R.toSource R.toBase).app S) := by
      have : Mono ((equalizer.ι R.toSource R.toBase).app S) := inferInstance
      exact (CategoryTheory.mono_iff_injective _).mp this
    have hF_ext : ∀ {z₁ z₂ : F_V.obj S},
        (pullback.fst R.isomToBase (yoneda.map q_T)).app S z₁ =
          (pullback.fst R.isomToBase (yoneda.map q_T)).app S z₂ →
        (pullback.snd R.isomToBase (yoneda.map q_T)).app S z₁ =
          (pullback.snd R.isomToBase (yoneda.map q_T)).app S z₂ → z₁ = z₂ := by
      intro z₁ z₂ h1 h2
      have hlim := isLimitPullbackConeMapOfIsLimit ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj S) _
        (pullbackIsPullback R.isomToBase (yoneda.map q_T))
      have heq : (TypeCat.ofHom (fun _ : PUnit.{u + 1} => z₁) : PUnit.{u + 1} ⟶ F_V.obj S) =
          TypeCat.ofHom (fun _ : PUnit.{u + 1} => z₂) :=
        hlim.hom_ext fun j => by
          cases j with
          | none => ext _; exact congrArg (R.isomToBase.app S) h1
          | some j => cases j with
            | left => ext _; exact h1
            | right => ext _; exact h2
      exact congrArg (fun φ => φ PUnit.unit) heq
    have hG_ext : ∀ {z₁ z₂ : G_V.obj S},
        (pullback.fst R_AA_to_UU (yoneda.map q_UU)).app S z₁ =
          (pullback.fst R_AA_to_UU (yoneda.map q_UU)).app S z₂ →
        (pullback.snd R_AA_to_UU (yoneda.map q_UU)).app S z₁ =
          (pullback.snd R_AA_to_UU (yoneda.map q_UU)).app S z₂ → z₁ = z₂ := by
      intro z₁ z₂ h1 h2
      have hlim := isLimitPullbackConeMapOfIsLimit ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj S) _
        (pullbackIsPullback R_AA_to_UU (yoneda.map q_UU))
      have heq : (TypeCat.ofHom (fun _ : PUnit.{u + 1} => z₁) : PUnit.{u + 1} ⟶ G_V.obj S) =
          TypeCat.ofHom (fun _ : PUnit.{u + 1} => z₂) :=
        hlim.hom_ext fun j => by
          cases j with
          | none => ext _; exact congrArg (R_AA_to_UU.app S) h1
          | some j => cases j with
            | left => ext _; exact h1
            | right => ext _; exact h2
      exact congrArg (fun φ => φ PUnit.unit) heq
    constructor
    · intro z₁ z₂ hz
      have hfst : toRAAObj S.unop z₁ = toRAAObj S.unop z₂ := by
        have h1 := congrArg (fun φ : F_V ⟶ R_AA.space => φ.app S z₁) hψ_fst
        have h2 := congrArg (fun φ : F_V ⟶ R_AA.space => φ.app S z₂) hψ_fst
        exact h1.symm.trans ((congrArg ((pullback.fst R_AA_to_UU (yoneda.map q_UU)).app S) hz).trans h2)
      have hsnd : (pullback.snd R.isomToBase (yoneda.map q_T)).app S z₁ =
          (pullback.snd R.isomToBase (yoneda.map q_T)).app S z₂ := by
        have h1 := congrArg (fun φ : F_V ⟶ yoneda.obj V => φ.app S z₁) hψ_snd_raw
        have h2 := congrArg (fun φ : F_V ⟶ yoneda.obj V => φ.app S z₂) hψ_snd_raw
        exact h1.symm.trans ((congrArg ((pullback.snd R_AA_to_UU (yoneda.map q_UU)).app S) hz).trans h2)
      refine hF_ext (hι_inj (hR_uniq ?_)) hsnd
      obtain ⟨e₁⟩ := htoRAA_equiv S.unop z₁
      obtain ⟨e₂⟩ := htoRAA_equiv S.unop z₂
      let e := e₁.symm ≪≫ eqToIso (by rw [hfst]) ≪≫ e₂
      have hw := e.hom.w
      have hf1 : (A.map.app ⟨S⟩).toFunctor.map e.hom.fst =
          (A.map.app ⟨S⟩).toFunctor.map (eqToHom (pt_inj (hom_eq (yoneda.obj A.U) e.hom.fst))) :=
        map_disc_eq (A.map.app ⟨S⟩).toFunctor _ _
      have hs1 : (A.map.app ⟨S⟩).toFunctor.map e.hom.snd =
          (A.map.app ⟨S⟩).toFunctor.map (eqToHom (pt_inj (hom_eq (yoneda.obj A.U) e.hom.snd))) :=
        map_disc_eq (A.map.app ⟨S⟩).toFunctor _ _
      rw [hf1, hs1] at hw
      have hConj : ∀ (v₁ v₂ : S.unop ⟶ V) (hv : v₁ = v₂)
          (α₁ : (a.app ⟨S⟩).toFunctor.obj ⟨⟨v₁ ≫ q_T⟩⟩ ≅ (a.app ⟨S⟩).toFunctor.obj ⟨⟨v₁ ≫ q_T⟩⟩)
          (α₂ : (a.app ⟨S⟩).toFunctor.obj ⟨⟨v₂ ≫ q_T⟩⟩ ≅ (a.app ⟨S⟩).toFunctor.obj ⟨⟨v₂ ≫ q_T⟩⟩)
          (hEqU : (⟨⟨v₁ ≫ q_U⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj ⟨S⟩) = ⟨⟨v₂ ≫ q_U⟩⟩),
          (A.map.app ⟨S⟩).toFunctor.map (eqToHom hEqU) ≫ (μIso' S.unop v₂ ≪≫ α₂ ≪≫ (μIso' S.unop v₂).symm).hom =
          (μIso' S.unop v₁ ≪≫ α₁ ≪≫ (μIso' S.unop v₁).symm).hom ≫ (A.map.app ⟨S⟩).toFunctor.map (eqToHom hEqU) →
          (a.app ⟨S⟩).toFunctor.map (eqToHom (by rw [hv] :
            (⟨⟨v₁ ≫ q_T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨S⟩) = ⟨⟨v₂ ≫ q_T⟩⟩)) ≫ α₂.hom =
          α₁.hom ≫ (a.app ⟨S⟩).toFunctor.map (eqToHom (by rw [hv] :
            (⟨⟨v₁ ≫ q_T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨S⟩) = ⟨⟨v₂ ≫ q_T⟩⟩)) := by
        rintro v₁ _ rfl α₁ α₂ hEqU h
        have hEqU_id : (A.map.app ⟨S⟩).toFunctor.map (eqToHom hEqU) = 𝟙 _ :=
          map_eqToHom_refl (A.map.app ⟨S⟩).toFunctor hEqU
        have hEqT_id : (a.app ⟨S⟩).toFunctor.map (eqToHom (rfl :
            (⟨⟨v₁ ≫ q_T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨S⟩) = ⟨⟨v₁ ≫ q_T⟩⟩)) = 𝟙 _ :=
          map_eqToHom_refl (a.app ⟨S⟩).toFunctor rfl
        rw [hEqU_id, Category.id_comp, Category.comp_id] at h
        rw [hEqT_id, Category.id_comp, Category.comp_id]
        have h' := congrArg (fun k => (μIso' S.unop v₁).inv ≫ k ≫ (μIso' S.unop v₁).hom) h
        simpa [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id] using h'
      have hα := hConj _ _ hsnd _ _ _ hw
      have hf_eq1 : ((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S
          ((pullback.fst R.isomToBase (yoneda.map q_T)).app S z₁)⟩⟩).fst =
          ⟨⟨((pullback.snd R.isomToBase (yoneda.map q_T)).app S z₁) ≫ q_T⟩⟩ :=
        pt_inj ((congrArg (fun φ : R.isomSpace ⟶ yoneda.obj T =>
          φ.app S ((pullback.fst R.isomToBase (yoneda.map q_T)).app S z₁))
          (equalizer.condition R.toSource R.toBase)).trans (hFV_eval S.unop z₁))
      have hs_eq1 : ((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S
          ((pullback.fst R.isomToBase (yoneda.map q_T)).app S z₁)⟩⟩).snd =
          ⟨⟨((pullback.snd R.isomToBase (yoneda.map q_T)).app S z₁) ≫ q_T⟩⟩ :=
        pt_inj (hFV_eval S.unop z₁)
      have hf_eq2 : ((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S
          ((pullback.fst R.isomToBase (yoneda.map q_T)).app S z₂)⟩⟩).fst =
          ⟨⟨((pullback.snd R.isomToBase (yoneda.map q_T)).app S z₂) ≫ q_T⟩⟩ :=
        pt_inj ((congrArg (fun φ : R.isomSpace ⟶ yoneda.obj T =>
          φ.app S ((pullback.fst R.isomToBase (yoneda.map q_T)).app S z₂))
          (equalizer.condition R.toSource R.toBase)).trans (hFV_eval S.unop z₂))
      have hs_eq2 : ((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S
          ((pullback.fst R.isomToBase (yoneda.map q_T)).app S z₂)⟩⟩).snd =
          ⟨⟨((pullback.snd R.isomToBase (yoneda.map q_T)).app S z₂) ≫ q_T⟩⟩ :=
        pt_inj (hFV_eval S.unop z₂)
      have hvt : (⟨⟨((pullback.snd R.isomToBase (yoneda.map q_T)).app S z₁) ≫ q_T⟩⟩ :
          (schemeStack T).toSchPseudofunctor.obj ⟨S⟩) =
          ⟨⟨((pullback.snd R.isomToBase (yoneda.map q_T)).app S z₂) ≫ q_T⟩⟩ := by rw [hsnd]
      refine ⟨CategoricalPullback.mkIso (eqToIso (hf_eq1.trans (hvt.trans hf_eq2.symm)))
        (eqToIso (hs_eq1.trans (hvt.trans hs_eq2.symm))) ?_⟩
      change (a.app ⟨S⟩).toFunctor.map (eqToHom hvt) ≫
          ((a.app ⟨S⟩).toFunctor.map (eqToHom hf_eq2.symm) ≫
            ((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S
              ((pullback.fst R.isomToBase (yoneda.map q_T)).app S z₂)⟩⟩).iso.hom ≫
            (a.app ⟨S⟩).toFunctor.map (eqToHom hs_eq2)) =
          ((a.app ⟨S⟩).toFunctor.map (eqToHom hf_eq1.symm) ≫
            ((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S
              ((pullback.fst R.isomToBase (yoneda.map q_T)).app S z₁)⟩⟩).iso.hom ≫
            (a.app ⟨S⟩).toFunctor.map (eqToHom hs_eq1)) ≫
          (a.app ⟨S⟩).toFunctor.map (eqToHom hvt) at hα
      have hα' := congrArg ((a.app ⟨S⟩).toFunctor.map (eqToHom hf_eq1) ≫ · ≫
        (a.app ⟨S⟩).toFunctor.map (eqToHom hs_eq2.symm)) hα
      have h1 : (a.app ⟨S⟩).toFunctor.map (eqToHom hf_eq1) ≫
          (a.app ⟨S⟩).toFunctor.map (eqToHom hf_eq1.symm) = 𝟙 _ :=
        map_eqToHom_symm (a.app ⟨S⟩).toFunctor hf_eq1
      have h2 : (a.app ⟨S⟩).toFunctor.map (eqToHom hs_eq2) ≫
          (a.app ⟨S⟩).toFunctor.map (eqToHom hs_eq2.symm) = 𝟙 _ :=
        map_eqToHom_symm (a.app ⟨S⟩).toFunctor hs_eq2
      have hL : (a.app ⟨S⟩).toFunctor.map (eqToHom hf_eq1) ≫
          (a.app ⟨S⟩).toFunctor.map (eqToHom hvt) ≫
          (a.app ⟨S⟩).toFunctor.map (eqToHom hf_eq2.symm) =
          (a.app ⟨S⟩).toFunctor.map (eqToHom (hf_eq1.trans (hvt.trans hf_eq2.symm))) := by
        rw [map_eqToHom_comp (a.app ⟨S⟩).toFunctor hvt hf_eq2.symm,
          map_eqToHom_comp (a.app ⟨S⟩).toFunctor hf_eq1 (hvt.trans hf_eq2.symm)]
      have hR : (a.app ⟨S⟩).toFunctor.map (eqToHom hs_eq1) ≫
          (a.app ⟨S⟩).toFunctor.map (eqToHom hvt) ≫
          (a.app ⟨S⟩).toFunctor.map (eqToHom hs_eq2.symm) =
          (a.app ⟨S⟩).toFunctor.map (eqToHom (hs_eq1.trans (hvt.trans hs_eq2.symm))) := by
        rw [map_eqToHom_comp (a.app ⟨S⟩).toFunctor hvt hs_eq2.symm,
          map_eqToHom_comp (a.app ⟨S⟩).toFunctor hs_eq1 (hvt.trans hs_eq2.symm)]
      have hα'' : ((a.app ⟨S⟩).toFunctor.map (eqToHom hf_eq1) ≫
          (a.app ⟨S⟩).toFunctor.map (eqToHom hvt) ≫
          (a.app ⟨S⟩).toFunctor.map (eqToHom hf_eq2.symm)) ≫
          ((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S
            ((pullback.fst R.isomToBase (yoneda.map q_T)).app S z₂)⟩⟩).iso.hom =
          ((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S
            ((pullback.fst R.isomToBase (yoneda.map q_T)).app S z₁)⟩⟩).iso.hom ≫
          ((a.app ⟨S⟩).toFunctor.map (eqToHom hs_eq1) ≫
          (a.app ⟨S⟩).toFunctor.map (eqToHom hvt) ≫
          (a.app ⟨S⟩).toFunctor.map (eqToHom hs_eq2.symm)) := by
        have hL' : (a.app ⟨S⟩).toFunctor.map (eqToHom hf_eq1) ≫
            ((a.app ⟨S⟩).toFunctor.map (eqToHom hvt) ≫
              (a.app ⟨S⟩).toFunctor.map (eqToHom hf_eq2.symm) ≫
              ((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S
                ((pullback.fst R.isomToBase (yoneda.map q_T)).app S z₂)⟩⟩).iso.hom ≫
              (a.app ⟨S⟩).toFunctor.map (eqToHom hs_eq2)) ≫
            (a.app ⟨S⟩).toFunctor.map (eqToHom hs_eq2.symm) =
            ((a.app ⟨S⟩).toFunctor.map (eqToHom hf_eq1) ≫
              (a.app ⟨S⟩).toFunctor.map (eqToHom hvt) ≫
              (a.app ⟨S⟩).toFunctor.map (eqToHom hf_eq2.symm)) ≫
            ((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S
              ((pullback.fst R.isomToBase (yoneda.map q_T)).app S z₂)⟩⟩).iso.hom := by
          simp only [Category.assoc, h2, Category.comp_id]
        have hR' : (a.app ⟨S⟩).toFunctor.map (eqToHom hf_eq1) ≫
            (((a.app ⟨S⟩).toFunctor.map (eqToHom hf_eq1.symm) ≫
              ((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S
                ((pullback.fst R.isomToBase (yoneda.map q_T)).app S z₁)⟩⟩).iso.hom ≫
              (a.app ⟨S⟩).toFunctor.map (eqToHom hs_eq1)) ≫
              (a.app ⟨S⟩).toFunctor.map (eqToHom hvt)) ≫
            (a.app ⟨S⟩).toFunctor.map (eqToHom hs_eq2.symm) =
            ((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S
              ((pullback.fst R.isomToBase (yoneda.map q_T)).app S z₁)⟩⟩).iso.hom ≫
            ((a.app ⟨S⟩).toFunctor.map (eqToHom hs_eq1) ≫
              (a.app ⟨S⟩).toFunctor.map (eqToHom hvt) ≫
              (a.app ⟨S⟩).toFunctor.map (eqToHom hs_eq2.symm)) := by
          simp only [← Category.assoc, h1, Category.id_comp]
        exact hL'.symm.trans (hα'.trans hR')
      rw [hL, hR] at hα''
      exact hα''
    · intro y
      let r := (toRObjSpec S.unop y).1
      let v := (pullback.snd R_AA_to_UU (yoneda.map q_UU)).app S y
      have hr_base : R.isomToBase.app S r = v ≫ q_T := by
        obtain ⟨e⟩ := (toRObjSpec S.unop y).2
        exact hom_eq (yoneda.obj T) e.hom.snd
      let hlimF := isLimitPullbackConeMapOfIsLimit ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj S) _
        (pullbackIsPullback R.isomToBase (yoneda.map q_T))
      let coneF : PullbackCone (R.isomToBase.app S) ((yoneda.map q_T).app S) :=
        PullbackCone.mk (TypeCat.ofHom (fun _ : PUnit.{u + 1} => r))
          (TypeCat.ofHom (fun _ : PUnit.{u + 1} => v)) (by ext _; exact hr_base)
      let z : F_V.obj S := (hlimF.lift coneF) PUnit.unit
      have hz_fst : (pullback.fst R.isomToBase (yoneda.map q_T)).app S z = r :=
        congrArg (fun φ => φ PUnit.unit) (hlimF.fac coneF WalkingCospan.left)
      have hz_snd : (pullback.snd R.isomToBase (yoneda.map q_T)).app S z = v :=
        congrArg (fun φ => φ PUnit.unit) (hlimF.fac coneF WalkingCospan.right)
      refine ⟨z, hG_ext ?_ ?_⟩
      · have h1 : (pullback.fst R_AA_to_UU (yoneda.map q_UU)).app S (ψ_hom.app S z) =
            toRAAObj S.unop z := congrArg (fun φ : F_V ⟶ R_AA.space => φ.app S z) hψ_fst
        rw [h1]
        apply hRAA_uniq
        obtain ⟨e₁⟩ := htoRAA_equiv S.unop z
        obtain ⟨eR⟩ := (toRObjSpec S.unop y).2
        have hgy1 : ((R_AA.equiv S).obj ⟨⟨(pullback.fst R_AA_to_UU (yoneda.map q_UU)).app S y⟩⟩).fst =
            (⟨⟨v ≫ q_U⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj ⟨S⟩) :=
          pt_inj (hGV_eval S.unop y).1
        have hgy2 : ((R_AA.equiv S).obj ⟨⟨(pullback.fst R_AA_to_UU (yoneda.map q_UU)).app S y⟩⟩).snd =
            (⟨⟨v ≫ q_U⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj ⟨S⟩) :=
          pt_inj (hGV_eval S.unop y).2
        have hgy1' : (⟨⟨((pullback.snd R.isomToBase (yoneda.map q_T)).app S z) ≫ q_U⟩⟩ :
            (schemeStack A.U).toSchPseudofunctor.obj ⟨S⟩) =
            ((R_AA.equiv S).obj ⟨⟨(pullback.fst R_AA_to_UU (yoneda.map q_UU)).app S y⟩⟩).fst := by
          rw [hz_snd]; exact hgy1.symm
        have hgy2' : (⟨⟨((pullback.snd R.isomToBase (yoneda.map q_T)).app S z) ≫ q_U⟩⟩ :
            (schemeStack A.U).toSchPseudofunctor.obj ⟨S⟩) =
            ((R_AA.equiv S).obj ⟨⟨(pullback.fst R_AA_to_UU (yoneda.map q_UU)).app S y⟩⟩).snd := by
          rw [hz_snd]; exact hgy2.symm
        have hrz1 : ((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S
            ((pullback.fst R.isomToBase (yoneda.map q_T)).app S z)⟩⟩).fst =
            ⟨⟨((pullback.snd R.isomToBase (yoneda.map q_T)).app S z) ≫ q_T⟩⟩ :=
          pt_inj ((congrArg (fun φ : R.isomSpace ⟶ yoneda.obj T =>
            φ.app S ((pullback.fst R.isomToBase (yoneda.map q_T)).app S z))
            (equalizer.condition R.toSource R.toBase)).trans (hFV_eval S.unop z))
        have hrz2 : ((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S
            ((pullback.fst R.isomToBase (yoneda.map q_T)).app S z)⟩⟩).snd =
            ⟨⟨((pullback.snd R.isomToBase (yoneda.map q_T)).app S z) ≫ q_T⟩⟩ :=
          pt_inj (hFV_eval S.unop z)
        have hcomm :
            (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy1') ≫
              ((R_AA.equiv S).obj ⟨⟨(pullback.fst R_AA_to_UU (yoneda.map q_UU)).app S y⟩⟩).iso.hom =
            (μIso' S.unop ((pullback.snd R.isomToBase (yoneda.map q_T)).app S z) ≪≫
              ((a.app ⟨S⟩).toFunctor.mapIso (eqToIso hrz1).symm ≪≫
                ((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S
                  ((pullback.fst R.isomToBase (yoneda.map q_T)).app S z)⟩⟩).iso ≪≫
                (a.app ⟨S⟩).toFunctor.mapIso (eqToIso hrz2)) ≪≫
              (μIso' S.unop ((pullback.snd R.isomToBase (yoneda.map q_T)).app S z)).symm).hom ≫
            (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy2') := by
          have hw := eR.hom.w
          have hf1 : (a.app ⟨S⟩).toFunctor.map eR.hom.fst =
              (a.app ⟨S⟩).toFunctor.map (eqToHom (pt_inj (hom_eq (yoneda.obj T) eR.hom.fst))) :=
            map_disc_eq (a.app ⟨S⟩).toFunctor _ _
          have hs1 : (a.app ⟨S⟩).toFunctor.map eR.hom.snd =
              (a.app ⟨S⟩).toFunctor.map (eqToHom (pt_inj (hom_eq (yoneda.obj T) eR.hom.snd))) :=
            map_disc_eq (a.app ⟨S⟩).toFunctor _ _
          rw [hf1, hs1] at hw
          generalize hzv : (pullback.snd R.isomToBase (yoneda.map q_T)).app S z = v' at hz_snd hgy1' hgy2' hrz1 hrz2 ⊢
          subst hz_snd
          generalize hzr : (pullback.fst R.isomToBase (yoneda.map q_T)).app S z = r₀ at hz_fst hrz1 hrz2 ⊢
          subst hz_fst
          simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc] at hw ⊢
          have hmid : (a.app ⟨S⟩).toFunctor.map (eqToHom hrz1.symm) ≫
              ((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S r⟩⟩).iso.hom ≫
              (a.app ⟨S⟩).toFunctor.map (eqToHom hrz2) =
              (μIso' S.unop v).inv ≫
                (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy1.symm) ≫
                ((R_AA.equiv S).obj ⟨⟨(pullback.fst R_AA_to_UU (yoneda.map q_UU)).app S y⟩⟩).iso.hom ≫
                (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy2) ≫
                (μIso' S.unop v).hom := by
            have h1 : (a.app ⟨S⟩).toFunctor.map (eqToHom (pt_inj (hom_eq (yoneda.obj T) eR.hom.snd))) =
                (a.app ⟨S⟩).toFunctor.map (eqToHom hrz2) :=
              map_disc_eq (a.app ⟨S⟩).toFunctor _ _
            have hl : (a.app ⟨S⟩).toFunctor.map (eqToHom hrz1.symm) ≫
                (a.app ⟨S⟩).toFunctor.map (eqToHom (pt_inj (hom_eq (yoneda.obj T) eR.hom.fst))) = 𝟙 _ :=
              map_eqToHom_symm (a.app ⟨S⟩).toFunctor hrz1.symm
            have hstep : (a.app ⟨S⟩).toFunctor.map (eqToHom hrz1.symm) ≫
                (((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S r⟩⟩).iso.hom ≫
                  (a.app ⟨S⟩).toFunctor.map (eqToHom (pt_inj (hom_eq (yoneda.obj T) eR.hom.snd)))) =
                (a.app ⟨S⟩).toFunctor.map (eqToHom hrz1.symm) ≫
                ((a.app ⟨S⟩).toFunctor.map (eqToHom (pt_inj (hom_eq (yoneda.obj T) eR.hom.fst))) ≫
                  (μIso' S.unop v).inv ≫
                  (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy1.symm) ≫
                  ((R_AA.equiv S).obj ⟨⟨(pullback.fst R_AA_to_UU (yoneda.map q_UU)).app S y⟩⟩).iso.hom ≫
                  (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy2) ≫
                  (μIso' S.unop v).hom) :=
              congrArg ((a.app ⟨S⟩).toFunctor.map (eqToHom hrz1.symm) ≫ ·) hw.symm
            rw [h1] at hstep
            calc (a.app ⟨S⟩).toFunctor.map (eqToHom hrz1.symm) ≫
                  ((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S r⟩⟩).iso.hom ≫
                  (a.app ⟨S⟩).toFunctor.map (eqToHom hrz2)
                = (a.app ⟨S⟩).toFunctor.map (eqToHom hrz1.symm) ≫
                  ((a.app ⟨S⟩).toFunctor.map (eqToHom (pt_inj (hom_eq (yoneda.obj T) eR.hom.fst))) ≫
                    (μIso' S.unop v).inv ≫
                    (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy1.symm) ≫
                    ((R_AA.equiv S).obj ⟨⟨(pullback.fst R_AA_to_UU (yoneda.map q_UU)).app S y⟩⟩).iso.hom ≫
                    (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy2) ≫
                    (μIso' S.unop v).hom) := hstep
              _ = ((a.app ⟨S⟩).toFunctor.map (eqToHom hrz1.symm) ≫
                    (a.app ⟨S⟩).toFunctor.map (eqToHom (pt_inj (hom_eq (yoneda.obj T) eR.hom.fst)))) ≫
                  (μIso' S.unop v).inv ≫
                  (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy1.symm) ≫
                  ((R_AA.equiv S).obj ⟨⟨(pullback.fst R_AA_to_UU (yoneda.map q_UU)).app S y⟩⟩).iso.hom ≫
                  (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy2) ≫
                  (μIso' S.unop v).hom := (Category.assoc _ _ _).symm
              _ = _ := by rw [hl, Category.id_comp]
          have hCancel2 : (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy2) ≫
              (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy2') = 𝟙 _ :=
            map_eqToHom_symm (A.map.app ⟨S⟩).toFunctor hgy2
          change (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy1') ≫
              ((R_AA.equiv S).obj ⟨⟨(pullback.fst R_AA_to_UU (yoneda.map q_UU)).app S y⟩⟩).iso.hom =
            (μIso' S.unop v).hom ≫
              (a.app ⟨S⟩).toFunctor.map (eqToHom hrz1.symm) ≫
              ((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S r⟩⟩).iso.hom ≫
              (a.app ⟨S⟩).toFunctor.map (eqToHom hrz2) ≫
              (μIso' S.unop v).inv ≫
              (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy2')
          calc (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy1') ≫
                ((R_AA.equiv S).obj ⟨⟨(pullback.fst R_AA_to_UU (yoneda.map q_UU)).app S y⟩⟩).iso.hom
              = (μIso' S.unop v).hom ≫ (μIso' S.unop v).inv ≫
                  (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy1.symm) ≫
                  ((R_AA.equiv S).obj ⟨⟨(pullback.fst R_AA_to_UU (yoneda.map q_UU)).app S y⟩⟩).iso.hom ≫
                  ((A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy2) ≫
                    (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy2')) := by
                rw [Iso.hom_inv_id_assoc, hCancel2, Category.comp_id]
            _ = (μIso' S.unop v).hom ≫
                  ((μIso' S.unop v).inv ≫
                    (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy1.symm) ≫
                    ((R_AA.equiv S).obj ⟨⟨(pullback.fst R_AA_to_UU (yoneda.map q_UU)).app S y⟩⟩).iso.hom ≫
                    (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy2) ≫
                    (μIso' S.unop v).hom) ≫
                  (μIso' S.unop v).inv ≫
                  (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy2') := by
                simp only [Category.assoc, Iso.hom_inv_id_assoc]
            _ = (μIso' S.unop v).hom ≫
                  ((a.app ⟨S⟩).toFunctor.map (eqToHom hrz1.symm) ≫
                    ((R.equiv S).obj ⟨⟨(equalizer.ι R.toSource R.toBase).app S r⟩⟩).iso.hom ≫
                    (a.app ⟨S⟩).toFunctor.map (eqToHom hrz2)) ≫
                  (μIso' S.unop v).inv ≫
                  (A.map.app ⟨S⟩).toFunctor.map (eqToHom hgy2') := by
                rw [hmid]
            _ = _ := by simp only [Category.assoc]
        exact ⟨e₁ ≪≫ CategoricalPullback.mkIso (eqToIso hgy1') (eqToIso hgy2') hcomm⟩
      · have h2 := congrArg (fun φ : F_V ⟶ yoneda.obj V => φ.app S z) hψ_snd_raw
        exact h2.trans hz_snd
  have : ∀ S : Scheme.{u}ᵒᵖ, IsIso (ψ_hom.app S) :=
    fun S => (isIso_iff_bijective (ψ_hom.app S)).2 (hψ_bij S)
  have hψ_iso : IsIso ψ_hom := NatIso.isIso_of_isIso_app ψ_hom
  let ψ : F_V ≅ G_V := asIso ψ_hom
  have hψ_snd : ψ.hom ≫ pullback.snd R_AA_to_UU (yoneda.map q_UU) =
      pullback.snd R.isomToBase (yoneda.map q_T) := pullback.lift_snd _ _ _
  -- Step 6: Compare the two étale atlases `E_V ⟶ G_V` and `π_V ⟶ F_V` over `V`.
  let g : π.U ⟶ T := yoneda.preimage (π.a ≫ R.isomToBase)
  have hg_map : yoneda.map g = π.a ≫ R.isomToBase := yoneda.map_preimage _
  let π_V : Scheme.{u} := pullback g q_T
  let g_V : π_V ⟶ V := pullback.snd g q_T
  let a₁ : yoneda.obj E_V ⟶ G_V :=
    pullback.lift (yoneda.map (pullback.fst e₁₂ q_UU) ≫ π_AA.a) (yoneda.map p_V) (by
      rw [Category.assoc, ← he₁₂_map, ← Functor.map_comp, pullback.condition, Functor.map_comp])
  let a₂ : yoneda.obj π_V ⟶ F_V :=
    pullback.lift (yoneda.map (pullback.fst g q_T) ≫ π.a) (yoneda.map g_V) (by
      rw [Category.assoc, ← hg_map, ← Functor.map_comp, pullback.condition, Functor.map_comp])
  -- Helper: pullback of an étale atlas is an étale atlas.
  have hAtlas_pb : ∀ {M' M : SchemePresheaf.{u}} {U' U : Scheme.{u}}
      {k : U' ⟶ U} {a' : yoneda.obj U' ⟶ M'} {a₀ : yoneda.obj U ⟶ M} {φ : M' ⟶ M},
      IsPullback (yoneda.map k) a' a₀ φ → EtaleAtlas a₀ → EtaleAtlas a' := by
    intro M' M U' U k a' a₀ φ hpb ha
    have hrep' : yoneda.relativelyRepresentable a' :=
      MorphismProperty.of_isPullback hpb ha.relativelyRepresentable
    have hiso : ∀ ⦃S : Scheme.{u}⦄ (t : yoneda.obj S ⟶ M'),
        ∃ (eS : hrep'.pullback t ≅ ha.relativelyRepresentable.pullback (t ≫ φ)),
          eS.hom ≫ ha.relativelyRepresentable.snd (t ≫ φ) = hrep'.snd t := by
      intro S t
      have hpb1 : IsPullback (yoneda.map (hrep'.fst' t)) (yoneda.map (hrep'.snd t)) a' t := by
        simpa [hrep'.map_fst' t] using hrep'.isPullback t
      have hpb_paste : IsPullback (yoneda.map (hrep'.fst' t ≫ k))
          (yoneda.map (hrep'.snd t)) a₀ (t ≫ φ) := by
        simpa [Functor.map_comp] using hpb1.paste_horiz hpb
      have hpb2 : IsPullback (yoneda.map (ha.relativelyRepresentable.fst' (t ≫ φ)))
          (yoneda.map (ha.relativelyRepresentable.snd (t ≫ φ))) a₀ (t ≫ φ) := by
        simpa [ha.relativelyRepresentable.map_fst' (t ≫ φ)] using
          ha.relativelyRepresentable.isPullback (t ≫ φ)
      refine ⟨yoneda.preimageIso (IsPullback.isoIsPullback _ _ hpb_paste hpb2), ?_⟩
      apply yoneda.map_injective
      rw [Functor.map_comp]
      have hmap : yoneda.map (yoneda.preimageIso (IsPullback.isoIsPullback _ _ hpb_paste hpb2)).hom =
          (IsPullback.isoIsPullback _ _ hpb_paste hpb2).hom := yoneda.map_preimage _
      rw [hmap]
      exact IsPullback.isoIsPullback_hom_snd _ _ hpb_paste hpb2
    refine EtaleAtlas.of_snd hrep' ?_ ?_
    · intro S t
      obtain ⟨eS, heS⟩ := hiso t
      have : Etale (ha.relativelyRepresentable.snd (t ≫ φ)) := ha.etale_snd (t ≫ φ)
      rw [← heS]; infer_instance
    · intro S t
      obtain ⟨eS, heS⟩ := hiso t
      have : Surjective (ha.relativelyRepresentable.snd (t ≫ φ)) := ha.surjective_snd (t ≫ φ)
      rw [← heS]; infer_instance
  have ha₁_atlas : EtaleAtlas a₁ := by
    have hpb_y : IsPullback (yoneda.map (pullback.fst e₁₂ q_UU)) (yoneda.map p_V)
        (π_AA.a ≫ R_AA_to_UU) (yoneda.map q_UU) := by
      simpa [he₁₂_map] using (IsPullback.of_hasPullback e₁₂ q_UU).map yoneda
    have hleft₁ : IsPullback (yoneda.map (pullback.fst e₁₂ q_UU))
        (a₁ ≫ pullback.snd R_AA_to_UU (yoneda.map q_UU)) (π_AA.a ≫ R_AA_to_UU) (yoneda.map q_UU) := by
      simpa [a₁] using hpb_y
    have hpb_a₁ : IsPullback (yoneda.map (pullback.fst e₁₂ q_UU)) a₁ π_AA.a
        (pullback.fst R_AA_to_UU (yoneda.map q_UU)) :=
      (IsPullback.of_right hleft₁.flip (by simp [a₁])
        (IsPullback.of_hasPullback R_AA_to_UU (yoneda.map q_UU)).flip).flip
    exact hAtlas_pb hpb_a₁ π_AA.isEtaleAtlas
  have ha₂_atlas : EtaleAtlas a₂ := by
    have hpb_y : IsPullback (yoneda.map (pullback.fst g q_T)) (yoneda.map g_V)
        (π.a ≫ R.isomToBase) (yoneda.map q_T) := by
      simpa [hg_map] using (IsPullback.of_hasPullback g q_T).map yoneda
    have hleft₂ : IsPullback (yoneda.map (pullback.fst g q_T))
        (a₂ ≫ pullback.snd R.isomToBase (yoneda.map q_T)) (π.a ≫ R.isomToBase) (yoneda.map q_T) := by
      simpa [a₂] using hpb_y
    have hpb_a₂ : IsPullback (yoneda.map (pullback.fst g q_T)) a₂ π.a
        (pullback.fst R.isomToBase (yoneda.map q_T)) :=
      (IsPullback.of_right hleft₂.flip (by simp [a₂])
        (IsPullback.of_hasPullback R.isomToBase (yoneda.map q_T)).flip).flip
    exact hAtlas_pb hpb_a₂ π.isEtaleAtlas
  -- Pull back `a₁` along `a₂ ≫ ψ.hom` to get a scheme `Z` with `Etale` + `Surjective` `Z ⟶ π_V`
  -- and `Etale` `Z ⟶ E_V` commuting over `V`.
  let Z : Scheme.{u} := ha₁_atlas.relativelyRepresentable.pullback (a₂ ≫ ψ.hom)
  let zE : Z ⟶ E_V := ha₁_atlas.relativelyRepresentable.fst' (a₂ ≫ ψ.hom)
  let zπ : Z ⟶ π_V := ha₁_atlas.relativelyRepresentable.snd (a₂ ≫ ψ.hom)
  have hzπ_et : Etale zπ := ha₁_atlas.etale_snd (a₂ ≫ ψ.hom)
  have hzπ_surj : Surjective zπ := ha₁_atlas.surjective_snd (a₂ ≫ ψ.hom)
  have hzE_et : Etale zE := by
    have hpb1 : IsPullback (yoneda.map zE) (yoneda.map zπ) a₁ (a₂ ≫ ψ.hom) := by
      simpa [zE, zπ, ha₁_atlas.relativelyRepresentable.map_fst'] using
        ha₁_atlas.relativelyRepresentable.isPullback (a₂ ≫ ψ.hom)
    have ha₂ψ : EtaleAtlas (a₂ ≫ ψ.hom) := ha₂_atlas.comp_iso ψ
    have hpb2 : IsPullback (yoneda.map (ha₂ψ.relativelyRepresentable.fst' a₁))
        (yoneda.map (ha₂ψ.relativelyRepresentable.snd a₁)) (a₂ ≫ ψ.hom) a₁ := by
      simpa [ha₂ψ.relativelyRepresentable.map_fst'] using ha₂ψ.relativelyRepresentable.isPullback a₁
    let eZ : Z ≅ ha₂ψ.relativelyRepresentable.pullback a₁ :=
      yoneda.preimageIso (IsPullback.isoIsPullback _ _ hpb1.flip hpb2)
    have hzE_eq : eZ.hom ≫ ha₂ψ.relativelyRepresentable.snd a₁ = zE := by
      apply yoneda.map_injective
      rw [Functor.map_comp]
      have hmap : yoneda.map eZ.hom = (IsPullback.isoIsPullback _ _ hpb1.flip hpb2).hom :=
        yoneda.map_preimage _
      rw [hmap]
      exact IsPullback.isoIsPullback_hom_snd _ _ hpb1.flip hpb2
    have : Etale (ha₂ψ.relativelyRepresentable.snd a₁) := ha₂ψ.etale_snd a₁
    rw [← hzE_eq]; infer_instance
  have hcomm_V : zπ ≫ g_V = zE ≫ p_V := by
    apply yoneda.map_injective
    have hw : yoneda.map zE ≫ a₁ = yoneda.map zπ ≫ a₂ ≫ ψ.hom := by
      simpa [zE, zπ, ha₁_atlas.relativelyRepresentable.map_fst'] using
        ha₁_atlas.relativelyRepresentable.w (a₂ ≫ ψ.hom)
    have hw' := congrArg (· ≫ pullback.snd R_AA_to_UU (yoneda.map q_UU)) hw
    simp only [Category.assoc, hψ_snd, a₁, a₂, pullback.lift_snd, ← Functor.map_comp] at hw'
    exact hw'.symm
  have hgV_lfp : LocallyOfFinitePresentation g_V := by
    have : LocallyOfFinitePresentation (zπ ≫ g_V) := by
      rw [hcomm_V]
      have : LocallyOfFinitePresentation zE := inferInstance
      infer_instance
    have : Smooth zπ := inferInstance
    exact LocallyOfFinitePresentation.of_comp_surjective zπ g_V
  -- Step 7: Fpqc descent of `LocallyOfFinitePresentation` along the smooth surjection `q_T : V ⟶ T`.
  have : Flat q_T := inferInstance
  have : LocallyOfFinitePresentation q_T := inferInstance
  have hcov : Presieve.singleton q_T ∈ Scheme.fpqcPrecoverage T :=
    Scheme.fppfPrecoverage_le_fpqcPrecoverage T (Scheme.Hom.singleton_mem_fppfPrecoverage q_T)
  let 𝒰 : Precoverage.ZeroHypercover.{0} Scheme.fpqcPrecoverage T :=
    { I₀ := PUnit
      X := fun _ => V
      f := fun _ => q_T
      mem₀ := by
        convert hcov using 1
        exact Presieve.ofArrows_pUnit q_T }
  exact (MorphismProperty.IsLocalAtTarget.iff_of_zeroHypercover
    (P := (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u})) 𝒰).2 (fun _ => hgV_lfp)

end HodgeAtoms.Stack.IntegralSubstack
