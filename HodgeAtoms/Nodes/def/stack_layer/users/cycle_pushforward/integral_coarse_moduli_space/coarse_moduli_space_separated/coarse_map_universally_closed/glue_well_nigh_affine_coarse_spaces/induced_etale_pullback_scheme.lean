module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_pullback_scheme_etale_space_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_pullback_scheme_affine

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Affine scheme presenting the 2-fibre product of a representable étale morphism with a
well-nigh affine chart: `P`, with `gP` and `vP` as its two projections, represents
`W' ×_W h_V` (Stacks Project, Tag 0DUQ, first diagram step). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_pullback_scheme"]
theorem wellNighAffine_coarseInduced_etale_pullbackScheme
    (W' W : StackInGroupoids.{u})
    (V' V : Scheme.{u}) (hV' : IsAffine V') (hV : IsAffine V)
    (v' : StackInGroupoids.Hom (schemeStack V') W')
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv' : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W'),
      ∃ (R : SpaceRep v' t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (g : StackInGroupoids.Hom W' W)
    (hg_et : IsRepresentableWith (HoldsViaSome @Etale) g) :
    ∃ (P : Scheme.{u}) (gP : P ⟶ V) (vP : StackInGroupoids.Hom (schemeStack P) W'),
      IsAffine P ∧ Etale gP ∧
      (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W'),
        ∃ (R : SpaceRep vP t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
          e.hom ≫ R.toBase = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) ∧
      (∃ (R : SpaceRep g v) (e : yoneda.obj P ≅ R.space),
        e.hom ≫ R.toBase = yoneda.map gP ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((ofPresheafHom e.hom).vcomp
            (R.bicategoricalEquivalence.hom.vcomp
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v)))
          vP)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (vP.vcomp g)
        ((ofPresheafHom (yoneda.map gP)).vcomp v)) := by
  classical
  have hg_et_copy := hg_et
  obtain ⟨hgW', hgW, hgrep⟩ := hg_et_copy
  obtain ⟨R0, hR0⟩ := hgrep V v
  obtain ⟨P, gP, e, hgP, he⟩ :=
    wellNighAffine_coarseInduced_etale_pullbackScheme_etaleSpace_scheme
      W' W V' V hV' hV v' v hv' hv g hg_et R0 hR0
  have hη : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (((ofPresheafHom e.hom).app a).toFunctor).IsEquivalence := by
    intro a
    refine Functor.IsEquivalence.mk' (((ofPresheafHom e.inv).app a).toFunctor) ?_ ?_
    · exact NatIso.ofComponents (fun x => eqToIso (by
        obtain ⟨⟨y⟩⟩ := x
        have h : e.inv.app a.as (e.hom.app a.as y) = y := by
          have h2 := congrArg (fun α : yoneda.obj P ⟶ yoneda.obj P =>
            ConcreteCategory.hom (α.app a.as) y) e.hom_inv_id
          simpa using h2
        exact congrArg ULift.up (congrArg Discrete.mk h.symm)))
        (fun {X Y} _ => Subsingleton.elim _ _)
    · exact NatIso.ofComponents (fun x => eqToIso (by
        obtain ⟨⟨y⟩⟩ := x
        have h : e.hom.app a.as (e.inv.app a.as y) = y := by
          have h2 := congrArg (fun α : R0.space ⟶ R0.space =>
            ConcreteCategory.hom (α.app a.as) y) e.inv_hom_id
          simpa using h2
        exact congrArg ULift.up (congrArg Discrete.mk h)))
        (fun {X Y} _ => Subsingleton.elim _ _)
  haveI : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (((ofPresheafHom e.hom).app a).toFunctor).IsEquivalence := hη
  let Eη : Bicategory.Equivalence
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P))
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R0.space) :=
    (ofPresheafHom e.hom).equivalenceOfIsEquivalence
  have hEη : Eη.hom = ofPresheafHom e.hom :=
    CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom _
  have ha_v : IsRepresentableWith (fun {F : SchemePresheaf.{u}} {T : Scheme.{u}}
      (q : F ⟶ yoneda.obj T) =>
      ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ F) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v := by
    refine ⟨fun T => (schemeStack V).isGroupoid T, hgW, fun T t => hv T t⟩
  have hfst := SpaceRep.firstProjection_isRepresentableWith (R := R0) hgW' ha_v
  have hvP_rep := IsRepresentableWith.comp_equivalence Eη hfst
  rw [hEη] at hvP_rep
  have hsquare : Nonempty (Pseudofunctor.StrongTrans.Modification
      (((ofPresheafHom e.hom).vcomp
        (R0.bicategoricalEquivalence.hom.vcomp
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).vcomp g)
      ((ofPresheafHom (yoneda.map gP)).vcomp v)) := by
    have s1 : Pseudofunctor.StrongTrans.Modification
        (((ofPresheafHom e.hom).vcomp
          (R0.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))).vcomp g)
        ((ofPresheafHom e.hom).vcomp
          ((R0.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v)).vcomp g)) :=
      (Pseudofunctor.StrongTrans.associator _ _ _).hom.as
    have s2 : Pseudofunctor.StrongTrans.Modification
        ((ofPresheafHom e.hom).vcomp
          ((R0.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v)).vcomp g))
        ((ofPresheafHom e.hom).vcomp
          (R0.bicategoricalEquivalence.hom.vcomp
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v).vcomp g))) :=
      (Pseudofunctor.StrongTrans.whiskerLeft _
        ⟨(Pseudofunctor.StrongTrans.associator _ _ _).hom.as⟩).as
    have s3 : Pseudofunctor.StrongTrans.Modification
        ((ofPresheafHom e.hom).vcomp
          (R0.bicategoricalEquivalence.hom.vcomp
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v).vcomp g)))
        ((ofPresheafHom e.hom).vcomp
          (R0.bicategoricalEquivalence.hom.vcomp
            ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g v).vcomp v))) :=
      (Pseudofunctor.StrongTrans.whiskerLeft _
        ⟨(Pseudofunctor.StrongTrans.whiskerLeft _
          ⟨(TauCeti.Stack.twoFiberProduct.iso g v).hom.as⟩).as⟩).as
    have s4 : Pseudofunctor.StrongTrans.Modification
        ((ofPresheafHom e.hom).vcomp
          (R0.bicategoricalEquivalence.hom.vcomp
            ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g v).vcomp v)))
        ((ofPresheafHom e.hom).vcomp
          ((R0.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g v)).vcomp v)) :=
      (Pseudofunctor.StrongTrans.whiskerLeft _
        ⟨(Pseudofunctor.StrongTrans.associator _ _ _).inv.as⟩).as
    have s5 : Pseudofunctor.StrongTrans.Modification
        ((ofPresheafHom e.hom).vcomp
          ((R0.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g v)).vcomp v))
        ((ofPresheafHom e.hom).vcomp
          ((ofPresheafHom R0.toBase).vcomp v)) :=
      (Pseudofunctor.StrongTrans.whiskerLeft _
        ⟨(Pseudofunctor.StrongTrans.whiskerRight
          R0.bicategoricalEquivalenceToBase.hom v).as⟩).as
    have s6 : Pseudofunctor.StrongTrans.Modification
        ((ofPresheafHom e.hom).vcomp
          ((ofPresheafHom R0.toBase).vcomp v))
        (((ofPresheafHom e.hom).vcomp (ofPresheafHom R0.toBase)).vcomp v) :=
      (Pseudofunctor.StrongTrans.associator _ _ _).inv.as
    have s7 : Pseudofunctor.StrongTrans.Modification
        (((ofPresheafHom e.hom).vcomp (ofPresheafHom R0.toBase)).vcomp v)
        ((ofPresheafHom (e.hom ≫ R0.toBase)).vcomp v) :=
      (Pseudofunctor.StrongTrans.whiskerRight
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp e.hom R0.toBase).inv v).as
    rw [he] at s7
    exact ⟨s1.vcomp (s2.vcomp (s3.vcomp (s4.vcomp (s5.vcomp (s6.vcomp s7)))))⟩
  refine ⟨P, gP, (ofPresheafHom e.hom).vcomp
      (R0.bicategoricalEquivalence.hom.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v)),
    wellNighAffine_coarseInduced_etale_pullbackScheme_affine W' W V' V hV' hV v' v hv' hv
      g hg_et R0 P gP e he,
    hgP, ?_, ⟨R0, e, he, ⟨?_⟩⟩, hsquare⟩
  · intro T t
    obtain ⟨_, _, hw⟩ := hvP_rep
    obtain ⟨R1, Z, e1, p, hp1, hp2, hp3, hp4, hp5⟩ := hw T t
    exact ⟨R1, Z, e1, p, hp1, hp2, hp3, hp4, hp5⟩
  · exact { app := fun _ => 𝟙 _ }

end HodgeAtoms.Stack
