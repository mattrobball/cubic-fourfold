module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalActionScalarCoordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalActionScalarCoordinate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_restriction_comparison_public.scalarSectionRestrictionIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_family_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_family_coherence

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

/-- A scalar family on the total category of a stack over `B`, with its unit, zero and
multiplication comparisons, is a pointed contracting affine-line action. -/
theorem exists_contractingA1Action_of_scalarFamily
    {B S : Scheme.{0}} (h : B ⟶ S) (Z : StackInGroupoids.{0})
    (πZ : StackInGroupoids.Hom Z (schemeStack B))
    (zeroSec : (schemeStack B).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (zeroOver : zeroSec ≫ πZ ≅ 𝟙 (schemeStack B).toSchPseudofunctor)
    (m : ∀ z : Z.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
      Z.toSchPseudofunctor.obj ⟨op z.base⟩)
    (πm : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      (πZ.app ⟨op z.base⟩).toFunctor.obj (m z s) ⟶
        (πZ.app ⟨op z.base⟩).toFunctor.obj z.fiber)
    (M : ∀ {z' z : Z.toSchPseudofunctor.CoGrothendieck} (k : z' ⟶ z) (s : Γ(z.base, ⊤))
      (s' : Γ(z'.base, ⊤)), k.base.appTop s = s' →
      ((⟨z'.base, m z' s'⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨z.base, m z s⟩))
    (M_base : ∀ {z' z : Z.toSchPseudofunctor.CoGrothendieck} (k : z' ⟶ z) (s s') (hs),
      (M k s s' hs).base = k.base)
    (M_id : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s) (hs), M (𝟙 z) s s hs = 𝟙 _)
    (M_comp : ∀ {z'' z' z : Z.toSchPseudofunctor.CoGrothendieck} (k : z'' ⟶ z') (l : z' ⟶ z)
      (s : Γ(z.base, ⊤)) (s' : Γ(z'.base, ⊤)) (s'' : Γ(z''.base, ⊤))
      (h1 : k.base.appTop s' = s'') (h2 : l.base.appTop s = s')
      (h3 : (k ≫ l).base.appTop s = s''),
      M (k ≫ l) s s'' h3 = M k s' s'' h1 ≫ M l s s' h2)
    (u : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      z ⟶ (⟨z.base, m z 1⟩ : Z.toSchPseudofunctor.CoGrothendieck))
    (u_base : ∀ z, (u z).base = 𝟙 z.base)
    (u_nat : ∀ {z' z : Z.toSchPseudofunctor.CoGrothendieck} (k : z' ⟶ z)
      (hs : k.base.appTop (1 : Γ(z.base, ⊤)) = 1), k ≫ u z = u z' ≫ M k 1 1 hs)
    (o : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      (⟨z.base, m z 0⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶
        ⟨z.base, (zeroSec.app ⟨op z.base⟩).toFunctor.obj
          ((πZ.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩)
    (o_base : ∀ z, (o z).base = 𝟙 z.base)
    (o_nat : ∀ {z' z : Z.toSchPseudofunctor.CoGrothendieck} (k : z' ⟶ z)
      (hs : k.base.appTop (0 : Γ(z.base, ⊤)) = 0),
      M k 0 0 hs ≫ o z =
        o z' ≫ (CategoryTheory.Pseudofunctor.CoGrothendieck.map (πZ ≫ zeroSec)).map k)
    (μ : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)),
      (⟨z.base, m z (s * t)⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶
        ⟨z.base, m ⟨z.base, m z t⟩ s⟩)
    (μ_base : ∀ z s t, (μ z s t).base = 𝟙 z.base)
    (μ_nat : ∀ {z' z : Z.toSchPseudofunctor.CoGrothendieck} (k : z' ⟶ z)
      (s t : Γ(z.base, ⊤)) (s' t' : Γ(z'.base, ⊤)) (_ : k.base.appTop s = s')
      (ht : k.base.appTop t = t') (hst : k.base.appTop (s * t) = s' * t')
      (hs' : (M k t t' ht).base.appTop s = s'),
      M k (s * t) (s' * t') hst ≫ μ z s t = μ z' s' t' ≫ M (M k t t' ht) s s' hs')
    (outer : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤))
      (e : (⟨z.base, m z (1 * s)⟩ : Z.toSchPseudofunctor.CoGrothendieck) = ⟨z.base, m z s⟩),
      μ z 1 s = eqToHom e ≫ u ⟨z.base, m z s⟩)
    (inner : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤))
      (e : (⟨z.base, m z (s * 1)⟩ : Z.toSchPseudofunctor.CoGrothendieck) = ⟨z.base, m z s⟩)
      (h' : (u z).base.appTop s = s),
      μ z s 1 = eqToHom e ≫ M (u z) s s h')
    (pent : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (r s t : Γ(z.base, ⊤))
      (e : (⟨z.base, m z (r * (s * t))⟩ : Z.toSchPseudofunctor.CoGrothendieck) =
        ⟨z.base, m z (r * s * t)⟩)
      (h' : (μ z s t).base.appTop r = r),
      μ z r (s * t) ≫ M (μ z s t) r r h' =
        eqToHom e ≫ μ z (r * s) t ≫ μ ⟨z.base, m z t⟩ r s) :
    ∃ (A : PointedContractingA1Action (schemeStack B) Z πZ (schemeStackMap h))
      (_hz : A.zeroSection = zeroSec)
      (η : ∀ d : (actionDomain (schemeStack B) Z πZ (schemeStackMap h)).CoGrothendieck,
        (A.action.app ⟨op d.base⟩).toFunctor.obj d.fiber ≅
          m ((CategoryTheory.Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
                (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).obj d)
            (normalActionScalarCoordinate πZ (schemeStackMap h) d)),
      (∀ {d' d : (actionDomain (schemeStack B) Z πZ (schemeStackMap h)).CoGrothendieck}
        (k : d' ⟶ d) (hk),
        (CategoryTheory.Pseudofunctor.CoGrothendieck.map A.action).map k ≫
            (ι Z.toSchPseudofunctor d.base).map (η d).hom =
          (ι Z.toSchPseudofunctor d'.base).map (η d').hom ≫
            M ((CategoryTheory.Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
                (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).map k)
              (normalActionScalarCoordinate πZ (schemeStackMap h) d)
              (normalActionScalarCoordinate πZ (schemeStackMap h) d') hk) ∧
      ∃ θ : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : Z.toSchPseudofunctor.obj ⟨op T⟩),
          (A.action.app ⟨op T⟩).toFunctor.obj
            ((scalarSectionOnTest πZ (schemeStackMap h) T s).obj z) ≅ m ⟨T, z⟩ s,
        (∀ T s z, ∃ e, (θ T s z).hom =
          (η ⟨T, (scalarSectionOnTest πZ (schemeStackMap h) T s).obj z⟩).hom ≫ eqToHom e) ∧
        (∀ T z, (ι Z.toSchPseudofunctor T).map ((A.unitIso T).hom.app z ≫ (θ T 1 z).hom) =
          u ⟨T, z⟩) ∧
        (∀ T z (e), (ι Z.toSchPseudofunctor T).map ((A.zeroIso T).hom.app z ≫ eqToHom e) =
          (ι Z.toSchPseudofunctor T).map (θ T 0 z).hom ≫ o ⟨T, z⟩) ∧
        (∀ T s t z, (ι Z.toSchPseudofunctor T).map ((A.assocIso T s t).hom.app z ≫
            (A.m T s).map (θ T t z).hom ≫ (θ T s (m ⟨T, z⟩ t)).hom) =
          (ι Z.toSchPseudofunctor T).map (θ T (s * t) z).hom ≫ μ ⟨T, z⟩ s t) := by
  have hXg : ∀ T : Scheme.{0}, IsGroupoid ((schemeStack B).toSchPseudofunctor.obj ⟨op T⟩) :=
    fun T => (schemeStack B).isGroupoid T
  have hS : ∀ (U : Scheme.{0}) (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (a b : (schemeStack U).toSchPseudofunctor.obj V) (p q : a ⟶ b), p = q :=
    fun U V a b p q => Discrete.hom_eq (X := a.down) (Y := b.down)
  obtain ⟨α, η, ηnat⟩ := exists_action_of_scalarFamily h Z πZ m @M @M_base M_id @M_comp
  have hobj : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : Z.toSchPseudofunctor.obj ⟨op T⟩),
      ((TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ).app ⟨op T⟩).toFunctor.obj ((scalarSectionOnTest πZ (schemeStackMap h) T s).obj z) = z :=
    fun T s z => scalarSectionOnTest_obj_snd πZ (schemeStackMap h) T s z
  have hc : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : Z.toSchPseudofunctor.obj ⟨op T⟩),
      normalActionScalarCoordinate πZ (schemeStackMap h) ⟨T, (scalarSectionOnTest πZ (schemeStackMap h) T s).obj z⟩ = s := by
    intro T s z
    rw [normalActionScalarCoordinate_eq]
    exact AffineSpace.homOfVector_appTop_coord _ _ _
  have hmap : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) {z z' : Z.toSchPseudofunctor.obj ⟨op T⟩} (f : z ⟶ z'),
      ((TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ).app ⟨op T⟩).toFunctor.map ((scalarSectionOnTest πZ (schemeStackMap h) T s).map f) =
        eqToHom (hobj T s z) ≫ f ≫ eqToHom (hobj T s z').symm :=
    fun T s z z' f => eq_of_heq ((heq_of_eq (scalarSectionOnTest_map_snd πZ (schemeStackMap h) T s f)).trans
      ((comp_eqToHom_heq f (hobj T s z').symm).symm.trans (eqToHom_comp_heq _ _).symm))
  have hrs : ∀ {R T : Scheme.{0}} (f : R ⟶ T) (s : Γ(T, ⊤)) (z : Z.toSchPseudofunctor.obj ⟨op T⟩),
      ((TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ).app ⟨op R⟩).toFunctor.map ((scalarSectionRestrictionIso (schemeStack B) Z πZ (schemeStackMap h) f s).hom.app z) ≫
          ((TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ).naturality f.op.toLoc).hom.toNatTrans.app ((scalarSectionOnTest πZ (schemeStackMap h) T s).obj z) =
        eqToHom (hobj R (f.appTop s) ((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)) ≫
          (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToHom (hobj T s z).symm) := by
    intro R T f s z
    refine (congrArg (fun q => q ≫ _)
      (scalarSectionRestrictionIso_hom_snd (schemeStack B) Z πZ (schemeStackMap h) f s z)).trans ?_
    rw [eqToHom_map]
    erw [eqToHom_trans]
  obtain ⟨unitIso, zeroIso, assocIso, θ, K⟩ :=
    exists_coherentFamily_of_scalarFamily (actionDomain (schemeStack B) Z πZ (schemeStackMap h)) Z.toSchPseudofunctor α (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ) (πZ ≫ zeroSec)
      (fun T => Z.isGroupoid T) (scalarSectionOnTest πZ (schemeStackMap h)) (fun f s => (scalarSectionRestrictionIso (schemeStack B) Z πZ (schemeStackMap h) f s).hom)
      (normalActionScalarCoordinate πZ (schemeStackMap h)) m @M @M_base @M_comp η @ηnat hobj hc @hmap @hrs
      u u_base @u_nat o o_base @o_nat μ μ_base @μ_nat outer inner pent
  have ov : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : (actionDomain (schemeStack B) Z πZ (schemeStackMap h)).obj V),
      Nonempty ((πZ.app V).toFunctor.obj ((α.app V).toFunctor.obj x) ≅
        (πZ.app V).toFunctor.obj (((TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ).app V).toFunctor.obj x)) := by
    intro V x
    have := hXg V.as.unop
    exact ⟨(πZ.app V).toFunctor.mapIso (η ⟨V.as.unop, x⟩) ≪≫ @asIso _ _ _ _
      (πm ((CategoryTheory.Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).obj ⟨V.as.unop, x⟩)
        (normalActionScalarCoordinate πZ (schemeStackMap h) ⟨V.as.unop, x⟩)) ((hXg V.as.unop).all_isIso _)⟩
  let actionOver : α ≫ πZ ≅ (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ) ≫ πZ :=
    Pseudofunctor.StrongTrans.isoMk
      (fun V => Cat.Hom.isoMk (NatIso.ofComponents (fun x => (ov V x).some)
        (fun _ => hS _ _ _ _ _ _)))
      (fun {V V'} f => by
        apply Cat.Hom₂.ext
        ext x
        exact hS _ _ _ _ _ _)
  have coh : coherentComparisons (schemeStack B) Z πZ (schemeStackMap h) zeroSec zeroOver α actionOver unitIso zeroIso
      assocIso (fun f s => scalarSectionRestrictionIso (schemeStack B) Z πZ (schemeStackMap h) f s) :=
    ⟨fun _ _ => hS _ _ _ _ _ _, fun _ _ => hS _ _ _ _ _ _,
      fun _ _ _ _ => hS _ _ _ _ _ _, K.outer, K.inner, K.pentagon,
      fun f s z => scalarSectionRestrictionIso_hom_snd (schemeStack B) Z πZ (schemeStackMap h) f s z,
      fun f z => K.unit_restrict f z, fun f z => K.zero_restrict f z,
      fun f s t z => K.mul_restrict f s t z⟩
  let A : PointedContractingA1Action (schemeStack B) Z πZ (schemeStackMap h) :=
    { zeroSection := zeroSec
      zeroSection_over := zeroOver
      action := α
      action_over := actionOver
      unitIso := unitIso
      zeroIso := zeroIso
      assocIso := assocIso
      restrictSection := fun f s => scalarSectionRestrictionIso (schemeStack B) Z πZ (schemeStackMap h) f s
      coherence := coh }
  refine ⟨A, rfl, η, fun k hk => ηnat k hk, θ, K.section_spec, K.unit_formula, ?_,
    K.assoc_formula⟩
  intro T z e
  exact (congrArg (ι Z.toSchPseudofunctor T).map (Category.comp_id _)).trans (K.zero_formula T z)

end HodgeAtoms.Stack
