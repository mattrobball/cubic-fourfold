module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_hom_section_presentation
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.def.stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.def.stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.LinearAlgebra.TensorProduct.Pi
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.underlying_presheaf_overlap_pullback

public section

open CategoryTheory Limits Opposite AlgebraicGeometry Pretriangulated
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory ZeroObject Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For any pseudofunctor `X`, the underlying morphism of algebraic spaces of every
morphism of `X_et` is étale. (SchPseudofunctor form of `etaleSiteHom_isEtale`, whose
proof never uses the Deligne--Mumford hypothesis.) -/
private theorem etaleSiteHom_isEtale_gen {X : SchPseudofunctor.{u}}
    {U V : AlgebraicSpaceEtaleObject X} (f : U ⟶ V) :
    IsEtaleSpaceHom (EtaleSiteHom.φ f) := by
  rw [isEtaleSpaceHom_iff]
  refine ⟨fun T => (ofAlgSpace U.V).isGroupoid T, fun T => (ofAlgSpace V.V).isGroupoid T,
    fun T t => ?_⟩
  let tX : (schemeStack T).toSchPseudofunctor ⟶ X :=
    t ≫ (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X)
  obtain ⟨RU, hU⟩ := U.isEtale.2.2 T tX
  obtain ⟨RV, hV⟩ := V.isEtale.2.2 T tX
  obtain ⟨ψ, σ, eP, h₁, h₂, h₃⟩ := chartHom_sectionPresentation
    (U.v : (ofAlgSpace U.V).toSchPseudofunctor ⟶ X)
    (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X)
    (EtaleSiteHom.φ f) (EtaleSiteHom.α f) (fun k x => EtaleSiteHom.α_naturality f k x) t RU RV
  have hq := holdsViaSome_etale_of_section_pullback RV.isAlgebraicSpace RU.toBase RV.toBase
    ψ σ _ eP h₁ h₂ h₃ hU hV
  obtain ⟨R, e, hb⟩ := exists_spaceRep_toBase_eq (X := U.V) (Y := V.V)
    (m := CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ f).hom) (t := t)
    (isAlgebraicSpace_pullback (EtaleSiteHom.φ f).hom (homOfStrongTrans t)
      U.V.property (IsAlgebraicSpace.yoneda_obj T) V.V.property)
    (IsPullback.of_hasPullback (EtaleSiteHom.φ f).hom (homOfStrongTrans t))
  refine ⟨R, ?_⟩
  have key : ∀ {S : SchemePresheaf.{u}}
      (e : S = pullback (EtaleSiteHom.φ f).hom (homOfStrongTrans t)),
      HoldsViaSome @Etale (eqToHom e ≫ pullback.snd (EtaleSiteHom.φ f).hom
        (homOfStrongTrans t)) := by
    rintro S rfl
    rw [eqToHom_refl, Category.id_comp]
    exact hq
  rw [hb]
  exact key e

/-- Fibre products in `X_et` for any pseudofunctor `X` (weak form: no universal
property): two arrows into a common object have a cone whose underlying square of
algebraic spaces is a pullback. (SchPseudofunctor form of the cone part of
`etaleSite_pullback_exists`.) -/
private theorem etaleSite_pullback_gen {X : SchPseudofunctor.{u}}
    {W₁ W₂ W : AlgebraicSpaceEtaleObject X} (f₁ : W₁ ⟶ W) (f₂ : W₂ ⟶ W) :
    ∃ (P : AlgebraicSpaceEtaleObject X) (a : P ⟶ W₁) (b : P ⟶ W₂),
      IsPullback (EtaleSiteHom.φ a).hom (EtaleSiteHom.φ b).hom
        (EtaleSiteHom.φ f₁).hom (EtaleSiteHom.φ f₂).hom ∧
      a ≫ f₁ = b ≫ f₂ := by
  obtain ⟨P, p₁, p₂, h, -, hpb⟩ :=
    underlyingPresheafOverlapPullback X W₁ W₂ W f₁ f₂
  exact ⟨P, p₁, p₂, hpb, h⟩

/-- In `X_et` of any pseudofunctor `X`, a covering sieve of `W` is jointly surjective
on the points of `W`. (SchPseudofunctor form of `etaleTopology_pointSurj_of_mem`.) -/
theorem etaleTopology_pointSurj_gen {X : SchPseudofunctor.{u}}
    {W : AlgebraicSpaceEtaleObject X} {S : Sieve W}
    (hS : S ∈ etaleTopology X W) :
    ∀ x : Points W.V.obj, ∃ (Z : AlgebraicSpaceEtaleObject X) (f : Z ⟶ W),
      S f ∧ ∃ y : Points Z.V.obj, Points.map (EtaleSiteHom.φ f).hom y = x := by
  classical
  have pointsRel_trans : ∀ {F : SchemePresheaf.{u}} {a b c : FieldPoint F},
      Points.Rel a b → Points.Rel b c → Points.Rel a c := by
    rintro F a b c ⟨L₁, hL₁, i₁, j₁, h₁⟩ ⟨L₂, hL₂, i₂, j₂, h₂⟩
    obtain ⟨K₁, hK₁, ⟨e₁⟩⟩ := (IsSpecOfField.iff L₁).1 hL₁
    obtain ⟨Kb, hKb, ⟨eb⟩⟩ := (IsSpecOfField.iff b.S).1 b.isSpecOfField
    obtain ⟨K₂, hK₂, ⟨e₂⟩⟩ := (IsSpecOfField.iff L₂).1 hL₂
    let : Field K₁ := hK₁.toField
    let : Field Kb := hKb.toField
    let : Field K₂ := hK₂.toField
    let φ₁ : Kb ⟶ K₁ := Spec.preimage (e₁.inv ≫ j₁ ≫ eb.hom)
    let φ₂ : Kb ⟶ K₂ := Spec.preimage (e₂.inv ≫ i₂ ≫ eb.hom)
    have hφ₁ : Spec.map φ₁ = e₁.inv ≫ j₁ ≫ eb.hom := Spec.map_preimage _
    have hφ₂ : Spec.map φ₂ = e₂.inv ≫ i₂ ≫ eb.hom := Spec.map_preimage _
    let : Algebra Kb K₁ := φ₁.hom.toAlgebra
    let : Algebra Kb K₂ := φ₂.hom.toAlgebra
    have hnt : Nontrivial (TensorProduct Kb K₁ K₂) := by
      have hinj : Function.Injective (TensorProduct.mk Kb K₁ K₂ 1) :=
        Module.FaithfullyFlat.tensorProduct_mk_injective (A := Kb) (B := K₁) K₂
      refine ⟨⟨(1 : K₁) ⊗ₜ[Kb] (1 : K₂), (1 : K₁) ⊗ₜ[Kb] (0 : K₂), fun heq => ?_⟩⟩
      exact one_ne_zero (hinj heq)
    obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal (TensorProduct Kb K₁ K₂)
    let K : CommRingCat.{u} := CommRingCat.of ((TensorProduct Kb K₁ K₂) ⧸ 𝔪)
    let : Field K := Ideal.Quotient.field 𝔪
    let q₁ : K₁ ⟶ K := CommRingCat.ofHom ((Ideal.Quotient.mk 𝔪).comp
      Algebra.TensorProduct.includeLeftRingHom)
    let q₂ : K₂ ⟶ K := CommRingCat.ofHom ((Ideal.Quotient.mk 𝔪).comp
      Algebra.TensorProduct.includeRight.toRingHom)
    have hq : φ₁ ≫ q₁ = φ₂ ≫ q₂ := by
      ext r
      change Ideal.Quotient.mk 𝔪 (algebraMap Kb K₁ r ⊗ₜ[Kb] (1 : K₂)) =
        Ideal.Quotient.mk 𝔪 ((1 : K₁) ⊗ₜ[Kb] algebraMap Kb K₂ r)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    let L : Scheme.{u} := Spec K
    have hL : IsSpecOfField L := IsSpecOfField.ofSpec K (Field.toIsField K)
    let p₁ : L ⟶ L₁ := Spec.map q₁ ≫ e₁.inv
    let p₂ : L ⟶ L₂ := Spec.map q₂ ≫ e₂.inv
    have hp : p₁ ≫ j₁ = p₂ ≫ i₂ := by
      calc p₁ ≫ j₁ = Spec.map q₁ ≫ (e₁.inv ≫ j₁ ≫ eb.hom) ≫ eb.inv := by
            simp [p₁, Category.assoc]
        _ = Spec.map q₁ ≫ Spec.map φ₁ ≫ eb.inv := by rw [← hφ₁]
        _ = Spec.map (φ₁ ≫ q₁) ≫ eb.inv := by rw [← Category.assoc, ← Spec.map_comp]
        _ = Spec.map (φ₂ ≫ q₂) ≫ eb.inv := by rw [hq]
        _ = Spec.map q₂ ≫ Spec.map φ₂ ≫ eb.inv := by rw [Spec.map_comp, Category.assoc]
        _ = Spec.map q₂ ≫ (e₂.inv ≫ i₂ ≫ eb.hom) ≫ eb.inv := by rw [hφ₂]
        _ = p₂ ≫ i₂ := by simp [p₂, Category.assoc]
    refine ⟨L, hL, p₁ ≫ i₁, p₂ ≫ j₂, ?_⟩
    have hm : ∀ {S₁ S₂ S₃ : Scheme.{u}} (u : S₁ ⟶ S₂) (v : S₂ ⟶ S₃) (x : F.obj (op S₃)),
        F.map (u ≫ v).op x = F.map u.op (F.map v.op x) := by
      intro S₁ S₂ S₃ u v x
      rw [op_comp, F.map_comp]; rfl
    calc F.map (p₁ ≫ i₁).op a.x = F.map p₁.op (F.map i₁.op a.x) := hm p₁ i₁ a.x
      _ = F.map p₁.op (F.map j₁.op b.x) := congrArg (F.map p₁.op) h₁
      _ = F.map (p₁ ≫ j₁).op b.x := (hm p₁ j₁ b.x).symm
      _ = F.map (p₂ ≫ i₂).op b.x := by rw [hp]
      _ = F.map p₂.op (F.map i₂.op b.x) := hm p₂ i₂ b.x
      _ = F.map p₂.op (F.map j₂.op c.x) := congrArg (F.map p₂.op) h₂
      _ = F.map (p₂ ≫ j₂).op c.x := (hm p₂ j₂ c.x).symm
  have pointsRel_of_mk_eq : ∀ {F : SchemePresheaf.{u}} {a b : FieldPoint F},
      Points.mk a = Points.mk b → Points.Rel a b := by
    intro F a b h
    have heqv := Points.eqvGen_of_mk_eq h
    clear h
    induction heqv with
    | rel _ _ hrel => exact hrel
    | refl x => exact ⟨x.S, x.isSpecOfField, 𝟙 _, 𝟙 _, rfl⟩
    | symm _ _ _ ih =>
      obtain ⟨L, hL, i, j, hij⟩ := ih
      exact ⟨L, hL, j, i, hij.symm⟩
    | trans _ _ _ _ _ ih₁ ih₂ => exact pointsRel_trans ih₁ ih₂
  let pointSurjTop : GrothendieckTopology (AlgebraicSpaceEtaleObject X) :=
    { sieves := fun W => {S | ∀ x : Points W.V.obj,
        ∃ (Z : AlgebraicSpaceEtaleObject X) (f : Z ⟶ W), S f ∧
          ∃ y : Points Z.V.obj, Points.map (EtaleSiteHom.φ f).hom y = x}
      top_mem' := fun W x => ⟨W, 𝟙 W, trivial, x, pointsMap_id _ x⟩
      pullback_stable' := fun W W' S h hS x' => by
        obtain ⟨Z, f, hf, y, hy⟩ := hS (Points.map (EtaleSiteHom.φ h).hom x')
        obtain ⟨P, a, b, hpb, hab⟩ := etaleSite_pullback_gen h f
        have haS : (S.pullback h) a := by
          change S (a ≫ h)
          rw [hab]
          exact S.downward_closed hf b
        obtain ⟨ax, rfl⟩ := Points.exists_rep x'
        obtain ⟨ay, rfl⟩ := Points.exists_rep y
        rw [Points.map_mk, Points.map_mk] at hy
        obtain ⟨L, hL, i, j, hij⟩ := pointsRel_of_mk_eq hy.symm
        have hnat₁ := NatTrans.naturality_apply (EtaleSiteHom.φ h).hom i.op ax.x
        have hnat₂ := NatTrans.naturality_apply (EtaleSiteHom.φ f).hom j.op ay.x
        have he : (EtaleSiteHom.φ h).hom.app (op L) (W'.V.obj.map i.op ax.x) =
            (EtaleSiteHom.φ f).hom.app (op L) (Z.V.obj.map j.op ay.x) :=
          hnat₁.trans (hij.trans hnat₂.symm)
        obtain ⟨p, hp₁, _⟩ := ((Types.isPullback_iff _ _ _ _).1 (hpb.app (op L))).2.2 _ _ he
        refine ⟨P, a, haS, Points.mk ⟨L, hL, p⟩, ?_⟩
        rw [Points.map_mk]
        refine Points.sound ⟨L, hL, 𝟙 L, i, ?_⟩
        have hid : W'.V.obj.map (𝟙 L).op ((EtaleSiteHom.φ a).hom.app (op L) p) =
            (EtaleSiteHom.φ a).hom.app (op L) p := by rw [op_id, W'.V.obj.map_id]; rfl
        exact hid.trans hp₁
      transitive' := fun W S hS R hR x => by
        obtain ⟨Z, f, hf, y, hy⟩ := hS x
        obtain ⟨Y, g, hg, z, hz⟩ := hR hf y
        refine ⟨Y, g ≫ f, hg, z, ?_⟩
        change Points.map ((EtaleSiteHom.φ g).hom ≫ (EtaleSiteHom.φ f).hom) z = x
        rw [pointsMap_comp, hz, hy] }
  have hle : etaleTopology X ≤ pointSurjTop := by
    rw [etaleTopology, Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
    intro W R hR x
    obtain ⟨Z, f, hf, y, hy⟩ := hR.2 x
    exact ⟨Z, f, ⟨Z, 𝟙 Z, f, hf, Category.id_comp f⟩, y, hy⟩
  exact hle W hS

/-- Finite refinement step: an étale covering of the terminal object of the slice over an
affine étale object `U` by affine objects, over each of which a sheaf `F` is presented,
refines to a finite such covering. -/
@[blueprint "def.stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_qcoh_finite_refine"]
theorem affineEtaleQcohFiniteRefine (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X)
    (A : Scheme.{u}) (hA : IsAffine A)
    (e : U.V ≅ AlgSpace.ofScheme.obj A)
    (F : SheafOfModules.{u + 1} ((structureSheaf X).over U))
    (I : Type (u + 1)) (W : I → Over U) (j : ∀ i, W i ⟶ Over.mk (𝟙 U))
    (hcov : Sieve.ofArrows W j ∈ ((etaleTopology X).over U) (Over.mk (𝟙 U)))
    (haff : ∀ i, IsAffineEtaleObject (W i).left)
    (hpres : ∀ i, Nonempty (F.over (W i)).Presentation) :
    ∃ (n : ℕ) (W' : Fin n → Over U) (j' : ∀ k, W' k ⟶ Over.mk (𝟙 U)),
      Sieve.ofArrows W' j' ∈ ((etaleTopology X).over U) (Over.mk (𝟙 U)) ∧
        (∀ k, IsAffineEtaleObject (W' k).left) ∧
        ∀ k, Nonempty (F.over (W' k)).Presentation := by
  classical
  have affine_hom_etale : ∀ {W' W₀ : AlgebraicSpaceEtaleObject X} {A' A₀ : Scheme.{u}}
      (e' : W'.V ≅ AlgSpace.ofScheme.obj A') (e₀ : W₀.V ≅ AlgSpace.ofScheme.obj A₀)
      (g : W' ⟶ W₀),
      Etale (yoneda.preimage (e'.inv.hom ≫ (EtaleSiteHom.φ g).hom ≫ e₀.hom.hom)) := by
    intro W' W₀ A' A₀ e' e₀ g
    let f : A' ⟶ A₀ := yoneda.preimage (e'.inv.hom ≫ (EtaleSiteHom.φ g).hom ≫ e₀.hom.hom)
    have hf : yoneda.map f = e'.inv.hom ≫ (EtaleSiteHom.φ g).hom ≫ e₀.hom.hom :=
      yoneda.map_preimage _
    have hEt := etaleSiteHom_isEtale_gen g
    obtain ⟨R, hR⟩ := ((isEtaleSpaceHom_iff _).1 hEt).2.2 A₀
      (CategoryTheory.Pseudofunctor.ofPresheafMap e₀.inv.hom)
    obtain ⟨k, hk⟩ := SpaceRep.exists_isPullback
      (m := CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ g).hom) R
    have hk' : IsPullback k R.toBase (EtaleSiteHom.φ g).hom e₀.inv.hom := hk
    let e_inv : yoneda.obj A₀ ⟶ W₀.V.obj := e₀.inv.hom
    let e_hom : W₀.V.obj ⟶ yoneda.obj A₀ := e₀.hom.hom
    let e'_inv : yoneda.obj A' ⟶ W'.V.obj := e'.inv.hom
    let e'_hom : W'.V.obj ⟶ yoneda.obj A' := e'.hom.hom
    have hpb_f : IsPullback e'_inv (yoneda.map f) (EtaleSiteHom.φ g).hom e_inv := by
      have he_hi : e_hom ≫ e_inv = 𝟙 W₀.V.obj := congrArg InducedCategory.Hom.hom e₀.hom_inv_id
      have he_ih : e_inv ≫ e_hom = 𝟙 (yoneda.obj A₀) := by
        change e₀.inv.hom ≫ e₀.hom.hom = 𝟙 (AlgSpace.ofScheme.obj A₀).obj
        exact congrArg InducedCategory.Hom.hom e₀.inv_hom_id
      have he'_hi : e'_hom ≫ e'_inv = 𝟙 W'.V.obj := congrArg InducedCategory.Hom.hom e'.hom_inv_id
      have he'_ih : e'_inv ≫ e'_hom = 𝟙 (yoneda.obj A') := by
        change e'.inv.hom ≫ e'.hom.hom = 𝟙 (AlgSpace.ofScheme.obj A').obj
        exact congrArg InducedCategory.Hom.hom e'.inv_hom_id
      have hcomm : e'_inv ≫ (EtaleSiteHom.φ g).hom = yoneda.map f ≫ e_inv := by
        rw [hf]
        calc e'_inv ≫ (EtaleSiteHom.φ g).hom
            = e'_inv ≫ (EtaleSiteHom.φ g).hom ≫ 𝟙 W₀.V.obj := by simp
          _ = e'_inv ≫ (EtaleSiteHom.φ g).hom ≫ (e_hom ≫ e_inv) := by rw [he_hi]
          _ = (e'_inv ≫ (EtaleSiteHom.φ g).hom ≫ e_hom) ≫ e_inv := by
              simp only [Category.assoc]
      have : IsIso e_inv := ⟨e_hom, he_ih, he_hi⟩
      have : IsIso e'_inv := ⟨e'_hom, he'_ih, he'_hi⟩
      exact IsPullback.of_horiz_isIso ⟨hcomm⟩
    let isoR : R.space ≅ yoneda.obj A' := hk'.isoIsPullback _ _ hpb_f
    have hfac : isoR.inv ≫ R.toBase = yoneda.map f := hk'.isoIsPullback_inv_snd _ _ hpb_f
    have hHVS : HoldsViaSome @Etale (yoneda.map f) := by
      obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).1 hR
      refine (holdsViaSome_iff_exists (yoneda.map f)).2
        ⟨⟨π.U, π.a ≫ isoR.hom, π.isEtaleAtlas.comp_iso isoR⟩, ?_⟩
      have heq : (π.a ≫ isoR.hom) ≫ yoneda.map f = π.a ≫ R.toBase := by
        rw [Category.assoc, ← hfac, Iso.hom_inv_id_assoc]
      show Etale (yoneda.preimage ((π.a ≫ isoR.hom) ≫ yoneda.map f))
      rw [heq]
      exact hπ
    exact (holdsViaSome_etale_iff_scheme_etale_component f).1 hHVS
  have hschemePtSurj : ∀ (T : Scheme.{u}) (pt : Points (yoneda.obj T)),
      ∃ x : T, schemePoint T x = pt := fun T pt => by
    refine Points.ind (fun fp => ?_) pt
    obtain ⟨K, hK, ⟨eK⟩⟩ := fp.isSpecOfField
    let _ := hK.toField
    let s0 : fp.S := eK.inv (⟨⊥, inferInstance⟩ : PrimeSpectrum K)
    let φ : fp.S ⟶ T := fp.x
    refine ⟨φ s0, Points.sound ⟨Spec (fp.S.residueField s0),
      ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      Spec.map (φ.residueFieldMap s0), fp.S.fromSpecResidueField s0, ?_⟩⟩
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φ s0
  have hu : Sieve.ofArrows (fun i => (W i).left) (fun i => (j i).left) ∈
      etaleTopology X U :=
    (GrothendieckTopology.ofArrows_mem_over_iff (etaleTopology X) W j).1 hcov
  have hptsW : ∀ x : Points U.V.obj, ∃ i, ∃ y : Points (W i).left.V.obj,
      Points.map (EtaleSiteHom.φ (j i).left).hom y = x := by
    intro x
    obtain ⟨Z, f, hf, y, hy⟩ := etaleTopology_pointSurj_gen hu x
    obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ f).1 hf
    refine ⟨i, Points.map (EtaleSiteHom.φ a).hom y, ?_⟩
    have hcomp : Points.map (EtaleSiteHom.φ (j i).left).hom
        (Points.map (EtaleSiteHom.φ a).hom y) = x := by
      rw [← pointsMap_comp]
      exact hy
    exact hcomp
  let Ai : I → Scheme.{u} := fun i => (haff i).choose
  let ei : ∀ i, (W i).left.V ≅ AlgSpace.ofScheme.obj (Ai i) :=
    fun i => (haff i).choose_spec.2.some
  let fi : ∀ i, Ai i ⟶ A := fun i =>
    yoneda.preimage ((ei i).inv.hom ≫ (EtaleSiteHom.φ (j i).left).hom ≫ e.hom.hom)
  have hfi_eq : ∀ i, yoneda.map (fi i) =
      (ei i).inv.hom ≫ (EtaleSiteHom.φ (j i).left).hom ≫ e.hom.hom :=
    fun i => yoneda.map_preimage _
  have hEtale_fi : ∀ i, Etale (fi i) := fun i => affine_hom_etale (ei i) e (j i).left
  have he_inv_hom : e.inv.hom ≫ e.hom.hom = 𝟙 (AlgSpace.ofScheme.obj A).obj :=
    congrArg InducedCategory.Hom.hom e.inv_hom_id
  have he_hom_inv : e.hom.hom ≫ e.inv.hom = 𝟙 U.V.obj :=
    congrArg InducedCategory.Hom.hom e.hom_inv_id
  have hei_hom_inv : ∀ i, (ei i).hom.hom ≫ (ei i).inv.hom = 𝟙 (W i).left.V.obj :=
    fun i => congrArg InducedCategory.Hom.hom (ei i).hom_inv_id
  have hfi : ∀ i, yoneda.map (fi i) ≫ e.inv.hom =
      (ei i).inv.hom ≫ (EtaleSiteHom.φ (j i).left).hom := fun i => by
    erw [hfi_eq i, Category.assoc, Category.assoc, he_hom_inv, Category.comp_id]
    rfl
  have hptsA : ∀ a : A, ∃ i, ∃ b : Ai i, fi i b = a := by
    intro a
    obtain ⟨i, y, hy⟩ := hptsW (Points.map e.inv.hom (schemePoint A a))
    obtain ⟨b, hb⟩ := hschemePtSurj (Ai i) (Points.map (ei i).hom.hom y)
    refine ⟨i, b, schemePoint_injective A ?_⟩
    have hcomp : (ei i).hom.hom ≫ yoneda.map (fi i) =
        (EtaleSiteHom.φ (j i).left).hom ≫ e.hom.hom := by
      rw [hfi_eq i]
      erw [← Category.assoc ((ei i).hom.hom) ((ei i).inv.hom)
        ((EtaleSiteHom.φ (j i).left).hom ≫ e.hom.hom), hei_hom_inv i, Category.id_comp]
    rw [← schemePoint_map (fi i) b, hb]
    erw [← pointsMap_comp, hcomp, pointsMap_comp, hy, ← pointsMap_comp, he_inv_hom]
    exact pointsMap_id _ _
  have hopen : ∀ i, IsOpen (Set.range (fi i)) := fun i => by
    have h1 : Etale (fi i) := hEtale_fi i
    have h2 : UniversallyOpen (fi i) := UniversallyOpen.of_flat (fi i)
    exact (fi i).isOpenMap.isOpen_range
  have : IsAffine A := hA
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i => Set.range (fi i)) hopen
    (fun a _ => by
      obtain ⟨i, b, hb⟩ := hptsA a
      exact Set.mem_iUnion.2 ⟨i, b, hb⟩)
  let eFin : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let p_i : Fin t.card → I := fun k => (eFin k).1
  have hsurjA : ∀ a : A, ∃ k, ∃ b : Ai (p_i k), fi (p_i k) b = a := by
    intro a
    have hx : a ∈ ⋃ i ∈ t, Set.range (fi i) := ht (Set.mem_univ a)
    simp only [Set.mem_iUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    have hp_eq : p_i (eFin.symm ⟨i, hi⟩) = i :=
      congrArg Subtype.val (eFin.apply_symm_apply ⟨i, hi⟩)
    exact ⟨eFin.symm ⟨i, hi⟩, hp_eq.symm ▸ hxi⟩
  refine ⟨t.card, fun k => W (p_i k), fun k => j (p_i k), ?_, fun k => haff (p_i k),
    fun k => hpres (p_i k)⟩
  rw [GrothendieckTopology.ofArrows_mem_over_iff]
  have hPre : (Sieve.ofArrows (fun k => (W (p_i k)).left)
      (fun k => (j (p_i k)).left)).arrows ∈ etalePrecoverage X U := by
    refine ⟨?_, ?_⟩
    · intro W₀ f hf
      exact etaleSiteHom_isEtale_gen f
    · intro x
      obtain ⟨a, ha⟩ := hschemePtSurj A (Points.map e.hom.hom x)
      obtain ⟨k, b, hb⟩ := hsurjA a
      refine ⟨(W (p_i k)).left, (j (p_i k)).left, Sieve.ofArrows_mk _ _ k,
        Points.map (ei (p_i k)).inv.hom (schemePoint (Ai (p_i k)) b), ?_⟩
      calc Points.map (EtaleSiteHom.φ (j (p_i k)).left).hom
            (Points.map (ei (p_i k)).inv.hom (schemePoint (Ai (p_i k)) b))
          = Points.map ((ei (p_i k)).inv.hom ≫ (EtaleSiteHom.φ (j (p_i k)).left).hom)
              (schemePoint (Ai (p_i k)) b) := (pointsMap_comp _ _ _).symm
        _ = Points.map (yoneda.map (fi (p_i k)) ≫ e.inv.hom)
              (schemePoint (Ai (p_i k)) b) :=
            congrArg (fun m => Points.map m _) (hfi (p_i k)).symm
        _ = Points.map e.inv.hom (Points.map (yoneda.map (fi (p_i k)))
              (schemePoint (Ai (p_i k)) b)) := pointsMap_comp _ _ _
        _ = Points.map e.inv.hom (schemePoint A a) := by erw [schemePoint_map, hb]
        _ = Points.map e.inv.hom (Points.map e.hom.hom x) :=
            congrArg (Points.map e.inv.hom) ha
        _ = x := by
            rw [← pointsMap_comp, he_hom_inv]
            exact pointsMap_id _ _
  change Sieve.ofArrows (fun k => (W (p_i k)).left) (fun k => (j (p_i k)).left) ∈
    (etalePrecoverage X).toGrothendieck U
  rw [← Sieve.generate_sieve (Sieve.ofArrows (fun k => (W (p_i k)).left)
    (fun k => (j (p_i k)).left))]
  exact Precoverage.generate_mem_toGrothendieck hPre

end HodgeAtoms.Stack
