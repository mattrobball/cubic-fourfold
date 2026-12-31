module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.local_lift_of_scheme_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.pullback_stack_chart_factors
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full_affine_lift_x_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full_affine_lift_x_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe u

/-- Essential surjectivity of the comparison of an étale stabilizer-preserving morphism of
well-nigh affine stacks with the base change of the induced map of affine coarse spaces: an
object of `W` and a point of the coarse space of `W0` over the same coarse point of `W` come
from an object of `W0` (Stacks Project, Lemma 106.13.5, Tag 0DUQ). -/
@[blueprint "well_nigh_affine_coarse_ess_surj"]
theorem wellNighAffine_coarse_essSurj
    (W0 W : StackInGroupoids.{u})
    (hW0 : IsAlgebraicStack W0) (hW : IsAlgebraicStack W)
    (V0 V : Scheme.{u}) (hV0 : IsAffine V0) (hV : IsAffine V)
    (π0 : StackInGroupoids.Hom (schemeStack V0) W0)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv0 : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V0).toSchPseudofunctor) (G := W0.toSchPseudofunctor) π0)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (B : Scheme.{u}) (hB : IsAffine B)
    (w0 : StackInGroupoids.Hom W0 (schemeStack B))
    (haff0 : ∀ (C : Scheme.{u}) (_hC : IsAffine C)
      (g : StackInGroupoids.Hom W0 (schemeStack C)),
      ∃! d : B ⟶ C,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))) g))
    (g : StackInGroupoids.Hom W0 W)
    (hg_et : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hg_stab : IsStabilizerPreserving g)
    (e : B ⟶ U)
    (heMod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e)))
      (g.vcomp w))) :
    ∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨op T⟩) (b : T ⟶ B),
      pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) = b ≫ e →
      ∃ y0 : W0.toSchPseudofunctor.obj ⟨op T⟩,
        Nonempty (((g.app ⟨op T⟩).toFunctor.obj y0) ≅ x) ∧
        pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj y0) = b := by
  obtain ⟨_, P, gP, vP, -, hvP, hgv, hlift, hinj⟩ :=
    wellNighAffine_coarse_etaleAtlas W0 W hW0 hW V0 V hV0 hV π0 v hv0 hv U w q hU hmod haff
      B hB w0 haff0 g hg_et hg_stab e heMod
  let eSt : StackInGroupoids.Hom (schemeStack B) (schemeStack U) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map e)
  have hwres : ∀ {T Z : Scheme.{u}} (p : Z ⟶ T) (x : W.toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj U) ((w.app ⟨op Z⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) =
        p ≫ pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) := by
    intro T Z p x
    exact hom_eq (yoneda.obj U) ((w.naturality p.op.toLoc).hom.toNatTrans.app x)
  have hw0res : ∀ {T Z : Scheme.{u}} (p : Z ⟶ T) (y : W0.toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj B) ((w0.app ⟨op Z⟩).toFunctor.obj
          ((W0.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y)) =
        p ≫ pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj y) := by
    intro T Z p y
    exact hom_eq (yoneda.obj B) ((w0.naturality p.op.toLoc).hom.toNatTrans.app y)
  have hwg : ∀ (T : Scheme.{u}) (y : W0.toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj ((g.app ⟨op T⟩).toFunctor.obj y)) =
        pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj y) ≫ e := by
    intro T y
    obtain ⟨m⟩ := heMod
    exact (hom_eq (yoneda.obj U) ((m.app ⟨op T⟩).toNatTrans.app y)).symm
  have hobj : ∀ (T : Scheme.{u}) (y : W0.toSchPseudofunctor.obj ⟨op T⟩),
      ((g.vcomp w).app ⟨op T⟩).toFunctor.obj y =
        ((w0.vcomp eSt).app ⟨op T⟩).toFunctor.obj y := by
    intro T y
    apply ULift.ext
    apply Discrete.ext
    exact hwg T y
  have cell : @Iso (W0.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g.vcomp w) (w0.vcomp eSt) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk (NatIso.ofComponents
        (fun y => eqToIso (hobj b.as.unop y))
        (fun _ => Discrete.hom_eq)))
      (by
        intro a b f
        ext y
        exact Discrete.hom_eq)
  let η : W0.toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} w eSt) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w eSt g w0 cell
  haveI : W0.toSchPseudofunctor.IsStack Scheme.fppfTopology := W0.isStack
  haveI : (TauCeti.Stack.twoFiberProduct.{u + 1, u} w eSt).IsPrestack Scheme.fppfTopology :=
    (twoFibreProductStack w eSt).isStack.toIsPrestack
  have hloc : η.IsLocallyEssSurj Scheme.fppfTopology := by
    refine ⟨fun {T} z => ?_⟩
    let zc : CategoricalPullback (w.app ⟨op T⟩).toFunctor (eSt.app ⟨op T⟩).toFunctor := z
    let b : T ⟶ B := pt (yoneda.obj B) zc.snd
    obtain ⟨Z, p, a, ⟨_, hpFlat, hpLfp, hpSurj⟩, ⟨ia⟩⟩ :=
      exists_local_lift_of_scheme_rep v
        (Q := fun _ _ p => IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
        (hv.2.2 T) zc.fst
    have hxb : pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj zc.fst) = b ≫ e :=
      hom_eq (yoneda.obj U) zc.iso.hom
    have haq : a ≫ q = (p ≫ b) ≫ e := by
      obtain ⟨m⟩ := hmod
      have h1 := hom_eq (yoneda.obj U) ((m.app ⟨op Z⟩).toNatTrans.app
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op Z⟩ from ⟨⟨a⟩⟩))
      change pt (yoneda.obj U) ((w.app ⟨op Z⟩).toFunctor.obj ((v.app ⟨op Z⟩).toFunctor.obj
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op Z⟩ from ⟨⟨a⟩⟩))) = a ≫ q at h1
      have h2 := hom_eq (yoneda.obj U) ((w.app ⟨op Z⟩).toFunctor.mapIso ia).hom
      rw [← h1, h2, hwres, hxb, Category.assoc]
    obtain ⟨c, hca, hcb⟩ := hlift Z a (p ≫ b) haq
    let y : W0.toSchPseudofunctor.obj ⟨op Z⟩ := (vP.app ⟨op Z⟩).toFunctor.obj
      (show (schemeStack P).toSchPseudofunctor.obj ⟨op Z⟩ from ⟨⟨c⟩⟩)
    have ha : (show (schemeStack V).toSchPseudofunctor.obj ⟨op Z⟩ from ⟨⟨c ≫ gP⟩⟩) =
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op Z⟩ from ⟨⟨a⟩⟩) := by
      rw [hca]
    have hsnd : (w0.app ⟨op Z⟩).toFunctor.obj y =
        ((schemeStack B).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj zc.snd := by
      apply ULift.ext
      apply Discrete.ext
      exact hcb
    let ey : (η.app ⟨op Z⟩).toFunctor.obj y ≅
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} w eSt).map p.op.toLoc).toFunctor.obj z :=
      CategoricalPullback.mkIso
        ((hgv Z c).some ≪≫ (v.app ⟨op Z⟩).toFunctor.mapIso (eqToIso ha) ≪≫ ia)
        (eqToIso hsnd) (by exact Discrete.hom_eq)
    have hcov : Sieve.ofArrows (fun _ : Unit => Z) (fun _ => p) ∈ Scheme.fppfTopology T := by
      have hpre : Presieve.ofArrows (fun _ : Unit => Z) (fun _ => p) ∈
          Scheme.fppfPrecoverage T :=
        (Scheme.ofArrows_mem_precoverage_iff _).2
          ⟨fun t => by
            obtain ⟨s, hs⟩ := hpSurj.surj t
            exact ⟨Unit.unit, s, hs⟩, fun _ => ⟨hpFlat, hpLfp⟩⟩
      exact Precoverage.generate_mem_toGrothendieck hpre
    refine ⟨_, hcov, ?_⟩
    rintro Y f ⟨_, h, _, ⟨i⟩, rfl⟩
    exact ⟨(W0.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj y,
      ⟨(Cat.Hom.toNatIso (η.naturality h.op.toLoc)).app y ≪≫
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} w eSt).map h.op.toLoc).toFunctor.mapIso ey ≪≫
        (Cat.Hom.toNatIso ((TauCeti.Stack.twoFiberProduct.{u + 1, u} w eSt).mapComp
          p.op.toLoc h.op.toLoc)).symm.app z⟩⟩
  have hfaith : ∀ (T : Scheme.{u}) (y₁ y₂ : W0.toSchPseudofunctor.obj ⟨op T⟩) (γ γ' : y₁ ⟶ y₂),
      (g.app ⟨op T⟩).toFunctor.map γ = (g.app ⟨op T⟩).toFunctor.map γ' → γ = γ' :=
    fun T y₁ y₂ γ γ' h =>
      glueWellNighAffine_localComparison_full_affine_liftX_unique g hg_stab (op T) y₁ y₂ γ γ' h
  have hfull : ∀ (T : Scheme.{u}) (y₁ y₂ : W0.toSchPseudofunctor.obj ⟨op T⟩)
      (α : (g.app ⟨op T⟩).toFunctor.obj y₁ ⟶ (g.app ⟨op T⟩).toFunctor.obj y₂),
      pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj y₁) =
        pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj y₂) →
      ∃ γ : y₁ ⟶ y₂, (g.app ⟨op T⟩).toFunctor.map γ = α := by
    intro T y₁ y₂ α hpt
    obtain ⟨Z₁, p₁, c₁, ⟨_, hf₁, hl₁, hs₁⟩, ⟨d₁⟩⟩ :=
      exists_local_lift_of_scheme_rep vP
        (Q := fun _ _ p => IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
        (hvP T) y₁
    obtain ⟨Z, p₂, c₂, ⟨_, hf₂, hl₂, hs₂⟩, ⟨d₂⟩⟩ :=
      exists_local_lift_of_scheme_rep vP
        (Q := fun _ _ p => IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
        (hvP Z₁) ((W0.toSchPseudofunctor.map p₁.op.toLoc).toFunctor.obj y₂)
    have := hf₁
    have := hf₂
    have := hl₁
    have := hl₂
    have := hs₁
    have := hs₂
    let p : Z ⟶ T := p₂ ≫ p₁
    have hpflat : Flat p := inferInstanceAs (Flat (p₂ ≫ p₁))
    have hplfp : LocallyOfFinitePresentation p :=
      inferInstanceAs (LocallyOfFinitePresentation (p₂ ≫ p₁))
    have hpsurj : Surjective p := inferInstanceAs (Surjective (p₂ ≫ p₁))
    let Y₁ := (W0.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y₁
    let Y₂ := (W0.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y₂
    let i₁ : (vP.app ⟨op Z⟩).toFunctor.obj
        (show (schemeStack P).toSchPseudofunctor.obj ⟨op Z⟩ from ⟨⟨p₂ ≫ c₁⟩⟩) ≅ Y₁ :=
      (Cat.Hom.toNatIso (vP.naturality p₂.op.toLoc)).app
          (show (schemeStack P).toSchPseudofunctor.obj ⟨op Z₁⟩ from ⟨⟨c₁⟩⟩) ≪≫
        (W0.toSchPseudofunctor.map p₂.op.toLoc).toFunctor.mapIso d₁ ≪≫
        (Cat.Hom.toNatIso (W0.toSchPseudofunctor.mapComp p₁.op.toLoc p₂.op.toLoc)).symm.app y₁
    let i₂ : (vP.app ⟨op Z⟩).toFunctor.obj
        (show (schemeStack P).toSchPseudofunctor.obj ⟨op Z⟩ from ⟨⟨c₂⟩⟩) ≅ Y₂ :=
      d₂ ≪≫
        (Cat.Hom.toNatIso (W0.toSchPseudofunctor.mapComp p₁.op.toLoc p₂.op.toLoc)).symm.app y₂
    have hptc : pt (yoneda.obj B) ((w0.app ⟨op Z⟩).toFunctor.obj ((vP.app ⟨op Z⟩).toFunctor.obj
          (show (schemeStack P).toSchPseudofunctor.obj ⟨op Z⟩ from ⟨⟨p₂ ≫ c₁⟩⟩))) =
        pt (yoneda.obj B) ((w0.app ⟨op Z⟩).toFunctor.obj ((vP.app ⟨op Z⟩).toFunctor.obj
          (show (schemeStack P).toSchPseudofunctor.obj ⟨op Z⟩ from ⟨⟨c₂⟩⟩))) := by
      have h1 := hom_eq (yoneda.obj B) ((w0.app ⟨op Z⟩).toFunctor.mapIso i₁).hom
      have h2 := hom_eq (yoneda.obj B) ((w0.app ⟨op Z⟩).toFunctor.mapIso i₂).hom
      rw [h1, h2]
      change pt (yoneda.obj B) ((w0.app ⟨op Z⟩).toFunctor.obj
          ((W0.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y₁)) =
        pt (yoneda.obj B) ((w0.app ⟨op Z⟩).toFunctor.obj
          ((W0.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y₂))
      rw [hw0res, hw0res, hpt]
    have hGT : IsGroupoid (W.toSchPseudofunctor.obj ⟨op T⟩) := W.isGroupoid T
    have hα : IsIso α := hGT.all_isIso α
    let n₁ := (Cat.Hom.toNatIso (g.naturality p.op.toLoc)).app y₁
    let n₂ := (Cat.Hom.toNatIso (g.naturality p.op.toLoc)).app y₂
    let α' : (g.app ⟨op Z⟩).toFunctor.obj Y₁ ≅ (g.app ⟨op Z⟩).toFunctor.obj Y₂ :=
      n₁ ≪≫ (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.mapIso (asIso α) ≪≫ n₂.symm
    have hv12 := hinj Z (p₂ ≫ c₁) c₂ hptc ⟨(hgv Z (p₂ ≫ c₁)).some.symm ≪≫
      (g.app ⟨op Z⟩).toFunctor.mapIso i₁ ≪≫ α' ≪≫
      (g.app ⟨op Z⟩).toFunctor.mapIso i₂.symm ≪≫ (hgv Z c₂).some⟩
    let δ : Y₁ ≅ Y₂ := i₁.symm ≪≫ hv12.some ≪≫ i₂
    obtain ⟨τ, hτ⟩ := ((isStabilizerPreserving_iff g).1 hg_stab Z Y₁).2 (α' ≪≫ ((g.app ⟨op Z⟩).toFunctor.mapIso δ).symm).hom
    replace hτ : (g.app ⟨op Z⟩).toFunctor.map τ =
        α'.hom ≫ (g.app ⟨op Z⟩).toFunctor.map δ.inv := hτ
    let γ' : Y₁ ⟶ Y₂ := τ ≫ δ.hom
    have hγ' : (g.app ⟨op Z⟩).toFunctor.map γ' = α'.hom := by
      simp only [γ', Functor.map_comp, hτ, Category.assoc]
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
    have hTγ' : (Pseudofunctor.StrongTrans.mapPullHom g) (f₁ := p) (f₂ := p) (M₁ := y₁) (M₂ := y₂) γ' =
        (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.map α :=
      (g.mapPullHom_eq_map_iff γ' _).2 hγ'
    have hcompat : ∀ ⦃Y : Scheme.{u}⦄ (q' : Y ⟶ T) (f₁ f₂ : Y ⟶ Z)
        (h₁ : f₁ ≫ p = q') (h₂ : f₂ ≫ p = q'),
        (W0.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map γ' ≫
            (CategoryTheory.Pseudofunctor.DescentData.ofObj
              (f := fun _ : Unit => p) y₂).hom (i₁ := Unit.unit) (i₂ := Unit.unit) q' f₁ f₂ h₁ h₂ =
          (CategoryTheory.Pseudofunctor.DescentData.ofObj
              (f := fun _ : Unit => p) y₁).hom (i₁ := Unit.unit) (i₂ := Unit.unit) q' f₁ f₂ h₁ h₂ ≫
            (W0.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map γ' := by
      intro Y q' f₁ f₂ h₁ h₂
      have hinjT : ∀ (φ ψ : (W0.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj Y₁ ⟶
            (W0.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj Y₂),
          (Pseudofunctor.StrongTrans.mapPullHom g) φ = (Pseudofunctor.StrongTrans.mapPullHom g) ψ → φ = ψ := by
        intro φ ψ h
        apply hfaith
        exact ((g.mapPullHom_eq_map_iff φ _).1 h).trans
          ((g.mapPullHom_eq_map_iff ψ _).1 rfl).symm
      apply hinjT
      have hD := ((W.toSchPseudofunctor.toDescentData (fun _ : Unit => p)).map α).comm
        q' (i₁ := Unit.unit) (i₂ := Unit.unit) f₁ f₂ h₁ h₂
      simp only [Pseudofunctor.DescentData.ofObj_hom]
      simp only [Pseudofunctor.toDescentData_map_hom] at hD
      change _ ≫ (_ ≫ _) = (_ ≫ _) ≫ _ at hD
      refine ((Pseudofunctor.StrongTrans.mapPullHom_comp g) _ _).trans ?_
      refine Eq.trans ?_ ((Pseudofunctor.StrongTrans.mapPullHom_comp g) _ _).symm
      refine (congrArg₂ (· ≫ ·) ((Pseudofunctor.StrongTrans.mapPullHom_map g) γ' f₁)
        (((Pseudofunctor.StrongTrans.mapPullHom_comp g) _ _).trans (congrArg₂ (· ≫ ·)
          (g.mapPullHom_mapComp'_inv p f₁ q' h₁ y₂)
          (g.mapPullHom_mapComp'_hom p f₂ q' h₂ y₂)))).trans ?_
      refine Eq.trans ?_ (congrArg₂ (· ≫ ·)
        (((Pseudofunctor.StrongTrans.mapPullHom_comp g) _ _).trans (congrArg₂ (· ≫ ·)
          (g.mapPullHom_mapComp'_inv p f₁ q' h₁ y₁)
          (g.mapPullHom_mapComp'_hom p f₂ q' h₂ y₁)))
        ((Pseudofunctor.StrongTrans.mapPullHom_map g) γ' f₂)).symm
      rw [hγ']
      simp only [α', n₁, n₂, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom,
        Iso.app_hom, Iso.app_inv, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
        Functor.map_comp, Category.assoc]
      have hcancel : ∀ (f : Y ⟶ Z) (y : W0.toSchPseudofunctor.obj ⟨op T⟩),
          (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((g.naturality p.op.toLoc).inv.toNatTrans.app y) ≫
            (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((g.naturality p.op.toLoc).hom.toNatTrans.app y) = 𝟙 _ := by
        intro f y
        rw [← Functor.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app]
        exact CategoryTheory.Functor.map_id _ _
      rw [reassoc_of% (hcancel f₁ y₂), reassoc_of% (hcancel f₂ y₁)]
      refine congrArg ((W.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map
        ((g.naturality p.op.toLoc).hom.toNatTrans.app y₁) ≫ ·) ?_
      have h := congrArg (· ≫ (W.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map
        ((g.naturality p.op.toLoc).inv.toNatTrans.app y₂)) hD
      refine Eq.trans ?_ (Eq.trans h ?_)
      · exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm
      · erw [Category.assoc, Category.assoc, Category.assoc]
    obtain ⟨γ, hγ⟩ := glueWellNighAffine_localComparison_full_affine_liftX_descent
      p hpflat hplfp hpsurj y₁ y₂ γ' hcompat
    refine ⟨γ, ?_⟩
    haveI : W.toSchPseudofunctor.IsPrestack Scheme.fppfTopology := W.isStack.toIsPrestack
    have hcov : Sieve.ofArrows (fun _ : Unit => Z) (fun _ => p) ∈ Scheme.fppfTopology T := by
      have hpre : Presieve.ofArrows (fun _ : Unit => Z) (fun _ => p) ∈
          Scheme.fppfPrecoverage T :=
        (Scheme.ofArrows_mem_precoverage_iff _).2
          ⟨fun t => by
            obtain ⟨s, hs⟩ := hpsurj.surj t
            exact ⟨Unit.unit, s, hs⟩, fun _ => ⟨hpflat, hplfp⟩⟩
      exact Precoverage.generate_mem_toGrothendieck hpre
    let ff := Pseudofunctor.fullyFaithfulToDescentData
      (F := W.toSchPseudofunctor) (f := fun _ : Unit => p) hcov
    apply ff.map_injective
    apply Pseudofunctor.DescentData.hom_ext
    intro _
    change (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.map
        ((g.app ⟨op T⟩).toFunctor.map γ) =
      (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.map α
    rw [← (Pseudofunctor.StrongTrans.mapPullHom_map g), hγ, hTγ']
  have hη : ∀ T : Scheme.{u}, (η.app (.mk (op T))).toFunctor.FullyFaithful := by
    intro T
    haveI : (η.app (.mk (op T))).toFunctor.Faithful :=
      ⟨fun {y₁ y₂} γ γ' h => hfaith T y₁ y₂ γ γ' (congrArg CategoricalPullback.Hom.fst h)⟩
    haveI : (η.app (.mk (op T))).toFunctor.Full := by
      refine ⟨fun {y₁ y₂} m => ?_⟩
      obtain ⟨γ, hγ⟩ := hfull T y₁ y₂ m.fst (hom_eq (yoneda.obj B) m.snd)
      exact ⟨γ, CategoricalPullback.hom_ext hγ Discrete.hom_eq⟩
    exact Functor.FullyFaithful.ofFullyFaithful _
  intro T x b hxb
  have hzeq : (w.app ⟨op T⟩).toFunctor.obj x =
      (eSt.app ⟨op T⟩).toFunctor.obj
        (show (schemeStack B).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨b⟩⟩) := by
    apply ULift.ext
    apply Discrete.ext
    exact hxb
  let z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} w eSt).obj ⟨op T⟩ :=
    show CategoricalPullback (w.app ⟨op T⟩).toFunctor (eSt.app ⟨op T⟩).toFunctor from
      { fst := x
        snd := show (schemeStack B).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨b⟩⟩
        iso := eqToIso hzeq }
  obtain ⟨y, ⟨ey⟩⟩ :=
    (Pseudofunctor.StrongTrans.essSurj_of_isLocallyEssSurj
      (J := Scheme.fppfTopology) η hη T).mem_essImage z
  refine ⟨y, ⟨(CategoricalPullback.π₁ (w.app ⟨op T⟩).toFunctor
    (eSt.app ⟨op T⟩).toFunctor).mapIso ey⟩, ?_⟩
  exact hom_eq (yoneda.obj B) ((CategoricalPullback.π₂ (w.app ⟨op T⟩).toFunctor
    (eSt.app ⟨op T⟩).toFunctor).mapIso ey).hom

end HodgeAtoms.Stack
