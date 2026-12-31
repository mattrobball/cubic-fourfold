module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.AtlasRelation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated.representable.finite_sections_classify_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.two_fibre_product_universal_comm_app
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.Diagonal
import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Etale

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- Auxiliary: the two raw comparison isomorphisms for the representations `R1` and
`R'0`, with their pointwise component formulas. -/
private theorem graphClosed_betaRaw
    (W' : StackInGroupoids.{u}) (V' : Scheme.{u})
    (v' : StackInGroupoids.Hom (schemeStack V') W')
    (πU : Scheme.{u}) (tUstack : StackInGroupoids.Hom (schemeStack πU) W')
    (R1 : SpaceRep v' tUstack) (R'0 : SpaceRep v' v') :
    ∃ (βraw1 : ofPresheafHom R1.toSource ≫ v' ≅ ofPresheafHom R1.toBase ≫ tUstack)
      (βraw0 : ofPresheafHom R'0.toSource ≫ v' ≅ ofPresheafHom R'0.toBase ≫ v')
      (hSrcObj1 : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
        (R1.objOf q).fst = ULift.up (Discrete.mk (R1.toSource.app (Opposite.op S) q)))
      (hBaseObj1 : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
        (R1.objOf q).snd = ULift.up (Discrete.mk (R1.toBase.app (Opposite.op S) q)))
      (hSrcObj0 : ∀ (S : Scheme.{u}) (q : R'0.space.obj (Opposite.op S)),
        (R'0.objOf q).fst = ULift.up (Discrete.mk (R'0.toSource.app (Opposite.op S) q)))
      (hBaseObj0 : ∀ (S : Scheme.{u}) (q : R'0.space.obj (Opposite.op S)),
        (R'0.objOf q).snd = ULift.up (Discrete.mk (R'0.toBase.app (Opposite.op S) q))),
      (∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
        ((βraw1.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj1 S q).symm) ≫
            (R1.objOf q).iso.hom ≫
            eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S q))) ∧
      (∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
        ((βraw1.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
          eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S q).symm) ≫
            (R1.objOf q).iso.inv ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj1 S q))) ∧
      (∀ (S : Scheme.{u}) (q : R'0.space.obj (Opposite.op S)),
        ((βraw0.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj0 S q).symm) ≫
            (R'0.objOf q).iso.hom ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj0 S q))) := by
  classical
  have hSrcObj1 : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      (R1.objOf q).fst = ULift.up (Discrete.mk (R1.toSource.app (Opposite.op S) q)) := by
    intro S q
    apply ULift.ext
    apply Discrete.ext
    have h := R1.toSource_app (Opposite.op S) q
    rw [← SpaceRep.objOf_eq] at h
    exact h.symm
  have hBaseObj1 : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      (R1.objOf q).snd = ULift.up (Discrete.mk (R1.toBase.app (Opposite.op S) q)) := by
    intro S q
    apply ULift.ext
    apply Discrete.ext
    have h := R1.toBase_app (Opposite.op S) q
    exact h.symm
  have hSrcObj0 : ∀ (S : Scheme.{u}) (q : R'0.space.obj (Opposite.op S)),
      (R'0.objOf q).fst = ULift.up (Discrete.mk (R'0.toSource.app (Opposite.op S) q)) := by
    intro S q
    apply ULift.ext
    apply Discrete.ext
    have h := R'0.toSource_app (Opposite.op S) q
    rw [← SpaceRep.objOf_eq] at h
    exact h.symm
  have hBaseObj0 : ∀ (S : Scheme.{u}) (q : R'0.space.obj (Opposite.op S)),
      (R'0.objOf q).snd = ULift.up (Discrete.mk (R'0.toBase.app (Opposite.op S) q)) := by
    intro S q
    apply ULift.ext
    apply Discrete.ext
    have h := R'0.toBase_app (Opposite.op S) q
    exact h.symm
  have hofPobj : ∀ {P Q : Scheme.{u}ᵒᵖ ⥤ Type u} (α : P ⟶ Q) (b : Scheme.{u}ᵒᵖ)
      (x : P.obj b),
      ((ofPresheafHom α).app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk x)) =
        ULift.up (Discrete.mk (α.app b x)) := by
    intro P Q α b x
    rfl
  have srcExists : ∀ (U T : Scheme.{u}) (G : SchPseudofunctor.{u})
      (a : (schemeStack U).toSchPseudofunctor ⟶ G)
      (t : (schemeStack T).toSchPseudofunctor ⟶ G) (RR : SpaceRep a t),
      ∃ e : RR.bicategoricalEquivalence.hom ≫
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a t ≅
          HodgeAtoms.Stack.ofPresheafHom RR.toSource,
        (∀ (b : Scheme.{u}ᵒᵖ)
          (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RR.space).obj ⟨b⟩),
          (e.hom.as.app ⟨b⟩).toNatTrans.app x =
            eqToHom (rfl : ((RR.bicategoricalEquivalence.hom ≫
                TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a t).app ⟨b⟩).toFunctor.obj x =
              ((ofPresheafHom RR.toSource).app ⟨b⟩).toFunctor.obj x)) ∧
        (∀ (b : Scheme.{u}ᵒᵖ)
          (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RR.space).obj ⟨b⟩),
          (e.inv.as.app ⟨b⟩).toNatTrans.app x =
            eqToHom (rfl : ((ofPresheafHom RR.toSource).app ⟨b⟩).toFunctor.obj x =
              ((RR.bicategoricalEquivalence.hom ≫
                TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a t).app ⟨b⟩).toFunctor.obj x)) := by
    intro U T G a t RR
    have thin (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x y : (schemeStack U).toSchPseudofunctor.obj b) (k l : x ⟶ y) : k = l := by
      let x' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj b.as)) := x
      let y' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj b.as)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
    let v := RR.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a t
    let w := HodgeAtoms.Stack.ofPresheafHom RR.toSource
    have component (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RR.space).obj b) :
        (v.app b).toFunctor.obj x = (w.app b).toFunctor.obj x := rfl
    refine ⟨Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (component b x))
        (by intros; exact thin b _ _ _ _)))
      (by intros; ext x; exact thin _ _ _ _ _), ?_, ?_⟩
    · intro b x
      rfl
    · intro b x
      rfl
  choose srcIso srcComp srcCompInv using srcExists
  have probeW1 : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      ((((srcIso V' πU _ v' tUstack R1) ▷ᵢ v').inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
        (v'.app ⟨Opposite.op S⟩).toFunctor.map (((srcIso V' πU _ v' tUstack R1).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) := by
    intro S q
    rfl
  have probeW2 : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      (((α_ R1.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v' tUstack) v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) = 𝟙 _ := by
    intro S q
    rfl
  have probeW3 : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      (((R1.bicategoricalEquivalence.hom ◁ᵢ twoFibreProductComm.{u, u + 1} v' tUstack).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
        ((R1.bicategoricalEquivalence.hom.app ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk q))).iso.hom := by
    intro S q
    rfl
  have probeW5 : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      (((Bicategory.whiskerRightIso R1.bicategoricalEquivalenceToBase tUstack).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
        (tUstack.app ⟨Opposite.op S⟩).toFunctor.map (((R1.bicategoricalEquivalenceToBase.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q)))) := by
    intro S q
    rfl
  have baseComp : ∀ {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T : Scheme.{u}}
      {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (RR : SpaceRep f t)
      (b : Scheme.{u}ᵒᵖ) (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RR.space).obj ⟨b⟩),
      (RR.bicategoricalEquivalenceToBase.hom.as.app ⟨b⟩).toNatTrans.app x =
        eqToHom (rfl : ((RR.bicategoricalEquivalence.hom ≫
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨b⟩).toFunctor.obj x =
          ((ofPresheafHom RR.toBase).app ⟨b⟩).toFunctor.obj x) := by
    intro F G f T t RR b x
    rfl
  have baseCompInv : ∀ {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T : Scheme.{u}}
      {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (RR : SpaceRep f t)
      (b : Scheme.{u}ᵒᵖ) (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RR.space).obj ⟨b⟩),
      (RR.bicategoricalEquivalenceToBase.inv.as.app ⟨b⟩).toNatTrans.app x =
        eqToHom (rfl : ((ofPresheafHom RR.toBase).app ⟨b⟩).toFunctor.obj x =
          ((RR.bicategoricalEquivalence.hom ≫
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t).app ⟨b⟩).toFunctor.obj x) := by
    intro F G f T t RR b x
    rfl
  have commComp : ∀ (b : Scheme.{u}ᵒᵖ)
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} v' tUstack).obj ⟨b⟩),
      ((twoFibreProductComm.{u, u + 1} v' tUstack).hom.as.app ⟨b⟩).toNatTrans.app y = y.iso.hom := by
    intro b y
    rfl
  have commCompInv : ∀ (b : Scheme.{u}ᵒᵖ)
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} v' tUstack).obj ⟨b⟩),
      ((twoFibreProductComm.{u, u + 1} v' tUstack).inv.as.app ⟨b⟩).toNatTrans.app y = y.iso.inv := by
    intro b y
    rfl
  have commComp0 : ∀ (b : Scheme.{u}ᵒᵖ)
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} v' v').obj ⟨b⟩),
      ((twoFibreProductComm.{u, u + 1} v' v').hom.as.app ⟨b⟩).toNatTrans.app y = y.iso.hom := by
    intro b y
    rfl
  have commComp0Inv : ∀ (b : Scheme.{u}ᵒᵖ)
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} v' v').obj ⟨b⟩),
      ((twoFibreProductComm.{u, u + 1} v' v').inv.as.app ⟨b⟩).toNatTrans.app y = y.iso.inv := by
    intro b y
    rfl
  have eqToIsoComp : ∀ {F G : SchPseudofunctor.{u}} (θ₁ θ₂ : F ⟶ G) (h : θ₁ = θ₂)
      (b : Scheme.{u}ᵒᵖ) (x : F.obj ⟨b⟩),
      ((eqToIso h).hom.as.app ⟨b⟩).toNatTrans.app x =
        eqToHom (congrArg (fun θ => (θ.app ⟨b⟩).toFunctor.obj x) h) := by
    intro F G θ₁ θ₂ h b x
    subst h
    rfl
  have eqToIsoCompInv : ∀ {F G : SchPseudofunctor.{u}} (θ₁ θ₂ : F ⟶ G) (h : θ₁ = θ₂)
      (b : Scheme.{u}ᵒᵖ) (x : F.obj ⟨b⟩),
      ((eqToIso h).inv.as.app ⟨b⟩).toNatTrans.app x =
        eqToHom (congrArg (fun θ => (θ.app ⟨b⟩).toFunctor.obj x) h).symm := by
    intro F G θ₁ θ₂ h b x
    subst h
    rfl
  have mapEqToHom : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
      {X Y : C} (h : X = Y), F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
    intro C D _ _ F X Y h
    subst h
    simp
  have compIsoComp : ∀ {P Q Rr : Scheme.{u}ᵒᵖ ⥤ Type u} (α : P ⟶ Q) (β : Q ⟶ Rr)
      (b : Scheme.{u}ᵒᵖ) (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩),
      ((CategoryTheory.Pseudofunctor.ofPresheafMapComp α β).hom.as.app ⟨b⟩).toNatTrans.app x =
        𝟙 _ := by
    intro P Q Rr α β b x
    rfl
  have compIsoCompInv : ∀ {P Q Rr : Scheme.{u}ᵒᵖ ⥤ Type u} (α : P ⟶ Q) (β : Q ⟶ Rr)
      (b : Scheme.{u}ᵒᵖ) (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩),
      ((CategoryTheory.Pseudofunctor.ofPresheafMapComp α β).inv.as.app ⟨b⟩).toNatTrans.app x =
        𝟙 _ := by
    intro P Q Rr α β b x
    rfl
  have hEobj1 : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      (R1.bicategoricalEquivalence.hom.app ⟨Opposite.op S⟩).toFunctor.obj
          (ULift.up (Discrete.mk q)) =
        R1.objOf q := by
    intro S q
    rfl
  have hEobj0 : ∀ (S : Scheme.{u}) (q : R'0.space.obj (Opposite.op S)),
      (R'0.bicategoricalEquivalence.hom.app ⟨Opposite.op S⟩).toFunctor.obj
          (ULift.up (Discrete.mk q)) =
        R'0.objOf q := by
    intro S q
    rfl
  have αCatHom : ∀ {C D E Fc : Cat.{u, u + 1}} (F : C ⟶ D) (G : D ⟶ E) (H : E ⟶ Fc) (x : C),
      ((α_ F G H).hom.toNatTrans.app x) = 𝟙 _ := by
    intro C D E Fc F G H x
    rfl
  have αCatHomInv : ∀ {C D E Fc : Cat.{u, u + 1}} (F : C ⟶ D) (G : D ⟶ E) (H : E ⟶ Fc) (x : C),
      ((α_ F G H).inv.toNatTrans.app x) = 𝟙 _ := by
    intro C D E Fc F G H x
    rfl
  have probeW4 : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      ((((α_ R1.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v' tUstack) tUstack).symm).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) = 𝟙 _ := by
    intro S q
    rfl
  have probeW1hom : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      ((((srcIso V' πU _ v' tUstack R1) ▷ᵢ v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
        (v'.app ⟨Opposite.op S⟩).toFunctor.map (((srcIso V' πU _ v' tUstack R1).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) := by
    intro S q
    rfl
  have probeW5inv : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      (((Bicategory.whiskerRightIso R1.bicategoricalEquivalenceToBase tUstack).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
        (tUstack.app ⟨Opposite.op S⟩).toFunctor.map (((R1.bicategoricalEquivalenceToBase.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q)))) := by
    intro S q
    rfl
  have probeW3inv : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      (((R1.bicategoricalEquivalence.hom ◁ᵢ twoFibreProductComm.{u, u + 1} v' tUstack).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
        ((R1.bicategoricalEquivalence.hom.app ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk q))).iso.inv := by
    intro S q
    rfl
  have probeW10inv : ∀ (S : Scheme.{u}) (q : R'0.space.obj (Opposite.op S)),
      ((((srcIso V' V' _ v' v' R'0) ▷ᵢ v').inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
        (v'.app ⟨Opposite.op S⟩).toFunctor.map (((srcIso V' V' _ v' v' R'0).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) := by
    intro S q
    rfl
  have probeW30 : ∀ (S : Scheme.{u}) (q : R'0.space.obj (Opposite.op S)),
      (((R'0.bicategoricalEquivalence.hom ◁ᵢ twoFibreProductComm.{u, u + 1} v' v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
        ((R'0.bicategoricalEquivalence.hom.app ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk q))).iso.hom := by
    intro S q
    rfl
  have probeW50 : ∀ (S : Scheme.{u}) (q : R'0.space.obj (Opposite.op S)),
      (((Bicategory.whiskerRightIso R'0.bicategoricalEquivalenceToBase v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
        (v'.app ⟨Opposite.op S⟩).toFunctor.map (((R'0.bicategoricalEquivalenceToBase.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q)))) := by
    intro S q
    rfl
  have probeW40 : ∀ (S : Scheme.{u}) (q : R'0.space.obj (Opposite.op S)),
      ((((α_ R'0.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v' v') v').symm).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) = 𝟙 _ := by
    intro S q
    rfl
  have probeW2inv : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      (((α_ R1.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v' tUstack) v').inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) = 𝟙 _ := by
    intro S q
    rfl
  have probeW4hom : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      (((α_ R1.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v' tUstack) tUstack).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) = 𝟙 _ := by
    intro S q
    rfl
  have probeW4inv : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      (((α_ R1.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v' tUstack) tUstack).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) = 𝟙 _ := by
    intro S q
    rfl
  have probeW20 : ∀ (S : Scheme.{u}) (q : R'0.space.obj (Opposite.op S)),
      (((α_ R'0.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v' v') v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) = 𝟙 _ := by
    intro S q
    rfl
  have probeW40inv : ∀ (S : Scheme.{u}) (q : R'0.space.obj (Opposite.op S)),
      (((α_ R'0.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v' v') v').inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) = 𝟙 _ := by
    intro S q
    rfl
  have βraw1Exists : ∃ e : ofPresheafHom R1.toSource ≫ v' ≅ ofPresheafHom R1.toBase ≫ tUstack,
      (∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
        ((e.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj1 S q).symm) ≫
            (R1.objOf q).iso.hom ≫
            eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S q))) ∧
      (∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
        ((e.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
          eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S q).symm) ≫
            (R1.objOf q).iso.inv ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj1 S q))) := by
    refine ⟨(Bicategory.whiskerRightIso (srcIso V' πU _ v' tUstack R1) v').symm ≪≫
        (α_ R1.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v' tUstack) v') ≪≫
        Bicategory.whiskerLeftIso R1.bicategoricalEquivalence.hom
          (twoFibreProductComm.{u, u + 1} v' tUstack) ≪≫
        (α_ R1.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v' tUstack) tUstack).symm ≪≫
        Bicategory.whiskerRightIso R1.bicategoricalEquivalenceToBase tUstack, ?_, ?_⟩
    · intro S q
      have hsplit : (((Bicategory.whiskerRightIso (srcIso V' πU _ v' tUstack R1) v').symm ≪≫
          (α_ R1.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v' tUstack) v') ≪≫
          Bicategory.whiskerLeftIso R1.bicategoricalEquivalence.hom (twoFibreProductComm.{u, u + 1} v' tUstack) ≪≫
          (α_ R1.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v' tUstack) tUstack).symm ≪≫
          Bicategory.whiskerRightIso R1.bicategoricalEquivalenceToBase tUstack).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q)) =
          ((((srcIso V' πU _ v' tUstack R1) ▷ᵢ v').symm.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) ≫
          (((α_ R1.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v' tUstack) v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) ≫
          (((R1.bicategoricalEquivalence.hom ◁ᵢ twoFibreProductComm.{u, u + 1} v' tUstack).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) ≫
          ((((α_ R1.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v' tUstack) tUstack).symm).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) ≫
          (((Bicategory.whiskerRightIso R1.bicategoricalEquivalenceToBase tUstack).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) := rfl
      refine hsplit.trans ?_
      simp only [Iso.symm_hom]
      have h1 : ((((srcIso V' πU _ v' tUstack R1) ▷ᵢ v').inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj1 S q).symm) := by
        rw [probeW1 S q, srcCompInv V' πU _ v' tUstack R1 (Opposite.op S) (ULift.up (Discrete.mk q))]; exact mapEqToHom _ _
      have h5 : (((Bicategory.whiskerRightIso R1.bicategoricalEquivalenceToBase tUstack).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
          eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S q)) := by
        rw [probeW5 S q, baseComp R1 (Opposite.op S) (ULift.up (Discrete.mk q))]; exact mapEqToHom _ _
      refine (congrArg₂ (· ≫ ·) h1 (congrArg₂ (· ≫ ·) (probeW2 S q) (congrArg₂ (· ≫ ·) (probeW3 S q) (congrArg₂ (· ≫ ·) (probeW4inv S q) h5)))).trans ?_
      erw [Category.id_comp ((((R1.bicategoricalEquivalence.hom.app ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk q))).iso.hom) ≫ 𝟙 _ ≫ (eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S q)))), Category.id_comp (eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S q)))]; exact rfl
    · intro S q
      have hsplit : (((Bicategory.whiskerRightIso (srcIso V' πU _ v' tUstack R1) v').symm ≪≫
          (α_ R1.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v' tUstack) v') ≪≫
          Bicategory.whiskerLeftIso R1.bicategoricalEquivalence.hom (twoFibreProductComm.{u, u + 1} v' tUstack) ≪≫
          (α_ R1.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v' tUstack) tUstack).symm ≪≫
          Bicategory.whiskerRightIso R1.bicategoricalEquivalenceToBase tUstack).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q)) =
          ((((((((Bicategory.whiskerRightIso R1.bicategoricalEquivalenceToBase tUstack)).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) ≫ ((((((α_ R1.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v' tUstack) tUstack).symm))).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q)))) ≫ ((((R1.bicategoricalEquivalence.hom ◁ᵢ twoFibreProductComm.{u, u + 1} v' tUstack)).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q)))) ≫ ((((α_ R1.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v' tUstack) v')).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q)))) ≫ (((((((srcIso V' πU _ v' tUstack R1) ▷ᵢ v').symm))).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q)))) := rfl
      refine hsplit.trans ?_
      simp only [Iso.symm_inv]
      have h5 : (((Bicategory.whiskerRightIso R1.bicategoricalEquivalenceToBase tUstack).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
          eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S q).symm) := by
        rw [probeW5inv S q, baseCompInv R1 (Opposite.op S) (ULift.up (Discrete.mk q))]; exact mapEqToHom _ _
      have h1 : ((((srcIso V' πU _ v' tUstack R1) ▷ᵢ v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj1 S q)) := by
        rw [probeW1hom S q, srcComp V' πU _ v' tUstack R1 (Opposite.op S) (ULift.up (Discrete.mk q))]; exact mapEqToHom _ _
      refine (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) h5 (probeW4hom S q)) (probeW3inv S q)) (probeW2inv S q)) h1).trans ?_
      erw [Category.comp_id (eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S q).symm)), Category.comp_id ((eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S q).symm)) ≫ (((R1.bicategoricalEquivalence.hom.app ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk q))).iso.inv)), Category.assoc (eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S q).symm)) (((R1.bicategoricalEquivalence.hom.app ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk q))).iso.inv) (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj1 S q)))]; exact rfl
  choose βraw1 βraw1Comp βraw1CompInv using βraw1Exists
  have βraw0Exists : ∃ e : ofPresheafHom R'0.toSource ≫ v' ≅ ofPresheafHom R'0.toBase ≫ v',
      ∀ (S : Scheme.{u}) (q : R'0.space.obj (Opposite.op S)),
        ((e.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj0 S q).symm) ≫
            (R'0.objOf q).iso.hom ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj0 S q)) := by
    refine ⟨(Bicategory.whiskerRightIso (srcIso V' V' _ v' v' R'0) v').symm ≪≫
        (α_ R'0.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v' v') v') ≪≫
        Bicategory.whiskerLeftIso R'0.bicategoricalEquivalence.hom
          (twoFibreProductComm.{u, u + 1} v' v') ≪≫
        (α_ R'0.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v' v') v').symm ≪≫
        Bicategory.whiskerRightIso R'0.bicategoricalEquivalenceToBase v', ?_⟩
    intro S q
    have hsplit : (((Bicategory.whiskerRightIso (srcIso V' V' _ v' v' R'0) v').symm ≪≫
        (α_ R'0.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v' v') v') ≪≫
        Bicategory.whiskerLeftIso R'0.bicategoricalEquivalence.hom (twoFibreProductComm.{u, u + 1} v' v') ≪≫
        (α_ R'0.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v' v') v').symm ≪≫
        Bicategory.whiskerRightIso R'0.bicategoricalEquivalenceToBase v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q)) =
        ((((srcIso V' V' _ v' v' R'0) ▷ᵢ v').symm.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) ≫
        (((α_ R'0.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v' v') v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) ≫
        (((R'0.bicategoricalEquivalence.hom ◁ᵢ twoFibreProductComm.{u, u + 1} v' v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) ≫
        ((((α_ R'0.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v' v') v').symm).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) ≫
        (((Bicategory.whiskerRightIso R'0.bicategoricalEquivalenceToBase v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) := rfl
    refine hsplit.trans ?_
    simp only [Iso.symm_hom]
    have h1 : ((((srcIso V' V' _ v' v' R'0) ▷ᵢ v').inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
        eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj0 S q).symm) := by
      rw [probeW10inv S q, srcCompInv V' V' _ v' v' R'0 (Opposite.op S) (ULift.up (Discrete.mk q))]; exact mapEqToHom _ _
    have h5 : (((Bicategory.whiskerRightIso R'0.bicategoricalEquivalenceToBase v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
        eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj0 S q)) := by
      rw [probeW50 S q, baseComp R'0 (Opposite.op S) (ULift.up (Discrete.mk q))]; exact mapEqToHom _ _
    refine (congrArg₂ (· ≫ ·) h1 (congrArg₂ (· ≫ ·) (probeW20 S q) (congrArg₂ (· ≫ ·) (probeW30 S q) (congrArg₂ (· ≫ ·) (probeW40inv S q) h5)))).trans ?_
    erw [Category.id_comp ((((R'0.bicategoricalEquivalence.hom.app ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk q))).iso.hom) ≫ 𝟙 _ ≫ (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj0 S q)))), Category.id_comp (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj0 S q)))]; exact rfl
  choose βraw0 βraw0Comp using βraw0Exists
  exact ⟨βraw1, βraw0, hSrcObj1, hBaseObj1, hSrcObj0, hBaseObj0, βraw1Comp, βraw1CompInv, βraw0Comp⟩

/-- Auxiliary (early part of `graphClosed_factors`): the isomorphisms `β1`, `β2`,
`κ0`, `eqζ1` and `eqζ2` for the chart pullback `PV`, with their pointwise component
formulas, extracted so that this component calculation is a separate declaration. -/
private theorem graphClosed_factorsEarly
    (W' W : StackInGroupoids.{u}) (V' V : Scheme.{u})
    (v' : StackInGroupoids.Hom (schemeStack V') W')
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (g : StackInGroupoids.Hom W' W)
    (R : SpaceRep g v)
    (π' : StackInGroupoids.Hom
      (TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheaf
        ⟨R.space, R.isAlgebraicSpace.isSheaf⟩) W')
    (π : EtalePresentation R.space)
    (tUstack : StackInGroupoids.Hom (schemeStack π.U) W')
    (htUstack : tUstack = (ofPresheafHom π.a).vcomp π')
    (Z : Scheme.{u}) (pZ : Z ⟶ π.U)
    (R1 : SpaceRep v' tUstack) (e1 : yoneda.obj Z ≅ R1.space)
    (hpZeq : e1.hom ≫ R1.toBase = yoneda.map pZ)
    (X' : Scheme.{u}) (R'0 : SpaceRep v' v') (e0 : yoneda.obj X' ≅ R'0.space)
    (t'X : X' ⟶ V') (ht'Xeq : e0.hom ≫ R'0.toBase = yoneda.map t'X)
    (PV : Scheme.{u}) (z1map z2map : PV ⟶ Z) (xmap : PV ⟶ X')
    (hζ1 : z1map ≫ yoneda.preimage (e1.hom ≫ R1.toSource) =
      xmap ≫ yoneda.preimage (e0.hom ≫ R'0.toSource))
    (hζ2 : z2map ≫ yoneda.preimage (e1.hom ≫ R1.toSource) = xmap ≫ t'X)
    (βraw1 : ofPresheafHom R1.toSource ≫ v' ≅ ofPresheafHom R1.toBase ≫ tUstack)
    (βraw0 : ofPresheafHom R'0.toSource ≫ v' ≅ ofPresheafHom R'0.toBase ≫ v')
    (hSrcObj1 : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      (R1.objOf q).fst = ULift.up (Discrete.mk (R1.toSource.app (Opposite.op S) q)))
    (hBaseObj1 : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      (R1.objOf q).snd = ULift.up (Discrete.mk (R1.toBase.app (Opposite.op S) q)))
    (hSrcObj0 : ∀ (S : Scheme.{u}) (q : R'0.space.obj (Opposite.op S)),
      (R'0.objOf q).fst = ULift.up (Discrete.mk (R'0.toSource.app (Opposite.op S) q)))
    (hBaseObj0 : ∀ (S : Scheme.{u}) (q : R'0.space.obj (Opposite.op S)),
      (R'0.objOf q).snd = ULift.up (Discrete.mk (R'0.toBase.app (Opposite.op S) q)))
    (βraw1Comp : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      ((βraw1.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
        eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj1 S q).symm) ≫
          (R1.objOf q).iso.hom ≫
          eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S q)))
    (βraw1CompInv : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      ((βraw1.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
        eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S q).symm) ≫
          (R1.objOf q).iso.inv ≫
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj1 S q)))
    (βraw0Comp : ∀ (S : Scheme.{u}) (q : R'0.space.obj (Opposite.op S)),
      ((βraw0.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
        eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj0 S q).symm) ≫
          (R'0.objOf q).iso.hom ≫
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj0 S q))) :
    ∃ (β1 : ofPresheafHom (yoneda.map (z1map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) ≫ v' ≅
        ofPresheafHom (yoneda.map (z1map ≫ pZ)) ≫ tUstack)
      (β2 : ofPresheafHom (yoneda.map (z2map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) ≫ v' ≅
        ofPresheafHom (yoneda.map (z2map ≫ pZ)) ≫ tUstack)
      (κ0 : ofPresheafHom (yoneda.map (xmap ≫ yoneda.preimage (e0.hom ≫ R'0.toSource))) ≫ v' ≅
        ofPresheafHom (yoneda.map (xmap ≫ t'X)) ≫ v')
      (eqζ1iso : ofPresheafHom (yoneda.map (z1map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) ≫ v' ≅
        ofPresheafHom (yoneda.map (xmap ≫ yoneda.preimage (e0.hom ≫ R'0.toSource))) ≫ v')
      (eqζ2iso : ofPresheafHom (yoneda.map (z2map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) ≫ v' ≅
        ofPresheafHom (yoneda.map (xmap ≫ t'X)) ≫ v')
      (hC1fst : ∀ (S : Scheme.{u}) (z : S ⟶ Z),
        (R1.objOf (e1.hom.app (Opposite.op S) z)).fst =
          ULift.up (Discrete.mk (z ≫ yoneda.preimage (e1.hom ≫ R1.toSource))))
      (hC1snd : ∀ (S : Scheme.{u}) (z : S ⟶ Z),
        (R1.objOf (e1.hom.app (Opposite.op S) z)).snd =
          ULift.up (Discrete.mk (z ≫ pZ)))
      (hCXfst : ∀ (S : Scheme.{u}) (x : S ⟶ X'),
        (R'0.objOf (e0.hom.app (Opposite.op S) x)).fst =
          ULift.up (Discrete.mk (x ≫ yoneda.preimage (e0.hom ≫ R'0.toSource))))
      (hCXsnd : ∀ (S : Scheme.{u}) (x : S ⟶ X'),
        (R'0.objOf (e0.hom.app (Opposite.op S) x)).snd =
          ULift.up (Discrete.mk (x ≫ t'X)))
      (hsζ1 : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
        s ≫ (z1map ≫ yoneda.preimage (e1.hom ≫ R1.toSource)) =
          s ≫ (xmap ≫ yoneda.preimage (e0.hom ≫ R'0.toSource)))
      (hsζ2 : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
        s ≫ (z2map ≫ yoneda.preimage (e1.hom ≫ R1.toSource)) = s ≫ (xmap ≫ t'X))
      (hTi : ∀ (S : Scheme.{u}) (m : S ⟶ π.U),
        (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk m)) =
          (π'.app ⟨Opposite.op S⟩).toFunctor.obj
            (ULift.up (Discrete.mk (π.a.app (Opposite.op S) m)))),
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((β1.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hC1fst S (s ≫ z1map)).symm) ≫
            (R1.objOf (e1.hom.app (Opposite.op S) (s ≫ z1map))).iso.hom ≫
            eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hC1snd S (s ≫ z1map)))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((β1.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hC1snd S (s ≫ z1map)).symm) ≫
            (R1.objOf (e1.hom.app (Opposite.op S) (s ≫ z1map))).iso.inv ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hC1fst S (s ≫ z1map)))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((β2.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hC1fst S (s ≫ z2map)).symm) ≫
            (R1.objOf (e1.hom.app (Opposite.op S) (s ≫ z2map))).iso.hom ≫
            eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hC1snd S (s ≫ z2map)))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((κ0.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXfst S (s ≫ xmap)).symm) ≫
            (R'0.objOf (e0.hom.app (Opposite.op S) (s ≫ xmap))).iso.hom ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXsnd S (s ≫ xmap)))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((eqζ1iso.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ1 S s)))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((eqζ2iso.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ2 S s)).symm)) := by
  classical
  have hζZmap : yoneda.map (yoneda.preimage (e1.hom ≫ R1.toSource)) =
      e1.hom ≫ R1.toSource := yoneda.map_preimage _
  have hσXmap : yoneda.map (yoneda.preimage (e0.hom ≫ R'0.toSource)) =
      e0.hom ≫ R'0.toSource := yoneda.map_preimage _
  have hpre1 : ∀ (S : Scheme.{u}) (z : S ⟶ Z),
      R1.toSource.app (Opposite.op S) (e1.hom.app (Opposite.op S) z) =
        z ≫ yoneda.preimage (e1.hom ≫ R1.toSource) := by
    intro S z
    calc R1.toSource.app (Opposite.op S) (e1.hom.app (Opposite.op S) z)
        = (e1.hom ≫ R1.toSource).app (Opposite.op S) z := rfl
      _ = (yoneda.map (yoneda.preimage (e1.hom ≫ R1.toSource))).app (Opposite.op S) z := by
          rw [hζZmap]
      _ = z ≫ yoneda.preimage (e1.hom ≫ R1.toSource) := rfl
  have hpre2 : ∀ (S : Scheme.{u}) (z : S ⟶ Z),
      R1.toBase.app (Opposite.op S) (e1.hom.app (Opposite.op S) z) = z ≫ pZ := by
    intro S z
    have h : (e1.hom ≫ R1.toBase).app (Opposite.op S) z =
        R1.toBase.app (Opposite.op S) (e1.hom.app (Opposite.op S) z) := rfl
    rw [hpZeq] at h
    exact h.symm
  have hpreX1 : ∀ (S : Scheme.{u}) (x : S ⟶ X'),
      R'0.toSource.app (Opposite.op S) (e0.hom.app (Opposite.op S) x) =
        x ≫ yoneda.preimage (e0.hom ≫ R'0.toSource) := by
    intro S x
    calc R'0.toSource.app (Opposite.op S) (e0.hom.app (Opposite.op S) x)
        = (e0.hom ≫ R'0.toSource).app (Opposite.op S) x := rfl
      _ = (yoneda.map (yoneda.preimage (e0.hom ≫ R'0.toSource))).app (Opposite.op S) x := by
          rw [hσXmap]
      _ = x ≫ yoneda.preimage (e0.hom ≫ R'0.toSource) := rfl
  have hpreX2 : ∀ (S : Scheme.{u}) (x : S ⟶ X'),
      R'0.toBase.app (Opposite.op S) (e0.hom.app (Opposite.op S) x) = x ≫ t'X := by
    intro S x
    have h : (e0.hom ≫ R'0.toBase).app (Opposite.op S) x =
        R'0.toBase.app (Opposite.op S) (e0.hom.app (Opposite.op S) x) := rfl
    rw [ht'Xeq] at h
    exact h.symm
  -- Object-level point identifications for the representation objects.
  have hC1fst : ∀ (S : Scheme.{u}) (z : S ⟶ Z),
      (R1.objOf (e1.hom.app (Opposite.op S) z)).fst =
        ULift.up (Discrete.mk (z ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) := by
    intro S z
    apply ULift.ext
    apply Discrete.ext
    have h := R1.toSource_app (Opposite.op S) (e1.hom.app (Opposite.op S) z)
    rw [hpre1 S z, ← SpaceRep.objOf_eq] at h
    exact h.symm
  have hC1snd : ∀ (S : Scheme.{u}) (z : S ⟶ Z),
      (R1.objOf (e1.hom.app (Opposite.op S) z)).snd =
        ULift.up (Discrete.mk (z ≫ pZ)) := by
    intro S z
    apply ULift.ext
    apply Discrete.ext
    have h := R1.toBase_app (Opposite.op S) (e1.hom.app (Opposite.op S) z)
    rw [hpre2 S z, SpaceRep.objOf_eq] at h
    exact h.symm
  have hCXfst : ∀ (S : Scheme.{u}) (x : S ⟶ X'),
      (R'0.objOf (e0.hom.app (Opposite.op S) x)).fst =
        ULift.up (Discrete.mk (x ≫ yoneda.preimage (e0.hom ≫ R'0.toSource))) := by
    intro S x
    apply ULift.ext
    apply Discrete.ext
    have h := R'0.toSource_app (Opposite.op S) (e0.hom.app (Opposite.op S) x)
    rw [hpreX1 S x, ← SpaceRep.objOf_eq] at h
    exact h.symm
  have hCXsnd : ∀ (S : Scheme.{u}) (x : S ⟶ X'),
      (R'0.objOf (e0.hom.app (Opposite.op S) x)).snd =
        ULift.up (Discrete.mk (x ≫ t'X)) := by
    intro S x
    apply ULift.ext
    apply Discrete.ext
    have h := R'0.toBase_app (Opposite.op S) (e0.hom.app (Opposite.op S) x)
    rw [hpreX2 S x, SpaceRep.objOf_eq] at h
    exact h.symm
  have hTi : ∀ (S : Scheme.{u}) (m : S ⟶ π.U),
      (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk m)) =
        (π'.app ⟨Opposite.op S⟩).toFunctor.obj
          (ULift.up (Discrete.mk (π.a.app (Opposite.op S) m))) := by
    intro S m
    rw [htUstack]
    rfl
  have eqToIsoComp : ∀ {F G : SchPseudofunctor.{u}} (θ₁ θ₂ : F ⟶ G) (h : θ₁ = θ₂)
      (b : Scheme.{u}ᵒᵖ) (x : F.obj ⟨b⟩),
      ((eqToIso h).hom.as.app ⟨b⟩).toNatTrans.app x =
        eqToHom (congrArg (fun θ => (θ.app ⟨b⟩).toFunctor.obj x) h) := by
    intro F G θ₁ θ₂ h b x
    subst h
    rfl
  have eqToIsoCompInv : ∀ {F G : SchPseudofunctor.{u}} (θ₁ θ₂ : F ⟶ G) (h : θ₁ = θ₂)
      (b : Scheme.{u}ᵒᵖ) (x : F.obj ⟨b⟩),
      ((eqToIso h).inv.as.app ⟨b⟩).toNatTrans.app x =
        eqToHom (congrArg (fun θ => (θ.app ⟨b⟩).toFunctor.obj x) h).symm := by
    intro F G θ₁ θ₂ h b x
    subst h
    rfl
  have mapEqToHom : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
      {X Y : C} (h : X = Y), F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
    intro C D _ _ F X Y h
    subst h
    simp
  have compIsoComp : ∀ {P Q Rr : Scheme.{u}ᵒᵖ ⥤ Type u} (α : P ⟶ Q) (β : Q ⟶ Rr)
      (b : Scheme.{u}ᵒᵖ) (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩),
      ((CategoryTheory.Pseudofunctor.ofPresheafMapComp α β).hom.as.app ⟨b⟩).toNatTrans.app x =
        𝟙 _ := by
    intro P Q Rr α β b x
    rfl
  have compIsoCompInv : ∀ {P Q Rr : Scheme.{u}ᵒᵖ ⥤ Type u} (α : P ⟶ Q) (β : Q ⟶ Rr)
      (b : Scheme.{u}ᵒᵖ) (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩),
      ((CategoryTheory.Pseudofunctor.ofPresheafMapComp α β).inv.as.app ⟨b⟩).toNatTrans.app x =
        𝟙 _ := by
    intro P Q Rr α β b x
    rfl
  have compP1srcExists : ∃ e : ofPresheafHom (yoneda.map z1map ≫ e1.hom) ≫
        ofPresheafHom R1.toSource ≅
      ofPresheafHom (yoneda.map (z1map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))),
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) (hpre1 S (s ≫ z1map)))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) (hpre1 S (s ≫ z1map))).symm) := by
    refine ⟨(CategoryTheory.Pseudofunctor.ofPresheafMapComp _ _).symm ≪≫
      eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap ((Category.assoc _ _ _).trans
        ((congrArg (yoneda.map z1map ≫ ·) hζZmap.symm).trans
          (CategoryTheory.Functor.map_comp yoneda _ _).symm))), ?_, ?_⟩
    · intro S s
      have h1 := compIsoCompInv (yoneda.map z1map ≫ e1.hom) R1.toSource (Opposite.op S) (ULift.up (Discrete.mk s))
      have h2 := eqToIsoComp (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} ((yoneda.map z1map ≫ e1.hom) ≫ R1.toSource)) (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (z1map ≫ yoneda.preimage (e1.hom ≫ R1.toSource)))) (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap ((Category.assoc _ _ _).trans ((congrArg (yoneda.map z1map ≫ ·) hζZmap.symm).trans (CategoryTheory.Functor.map_comp yoneda _ _).symm))) (Opposite.op S) (ULift.up (Discrete.mk s))
      refine (CategoryTheory.Cat.Hom₂.comp_app _ _ _).trans ?_
      rw [Iso.symm_hom, h1, h2]; exact Category.id_comp _
    · intro S s
      have h1 := eqToIsoCompInv (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} ((yoneda.map z1map ≫ e1.hom) ≫ R1.toSource)) (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (z1map ≫ yoneda.preimage (e1.hom ≫ R1.toSource)))) (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap ((Category.assoc _ _ _).trans ((congrArg (yoneda.map z1map ≫ ·) hζZmap.symm).trans (CategoryTheory.Functor.map_comp yoneda _ _).symm))) (Opposite.op S) (ULift.up (Discrete.mk s))
      have h2 := compIsoComp (yoneda.map z1map ≫ e1.hom) R1.toSource (Opposite.op S) (ULift.up (Discrete.mk s))
      refine (CategoryTheory.Cat.Hom₂.comp_app _ _ _).trans ?_
      rw [Iso.symm_inv, h1, h2]; exact Category.comp_id _
  choose compP1src compP1srcComp compP1srcCompInv using compP1srcExists
  have compP1baseExists : ∃ e : ofPresheafHom (yoneda.map z1map ≫ e1.hom) ≫
        ofPresheafHom R1.toBase ≅
      ofPresheafHom (yoneda.map (z1map ≫ pZ)),
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) (hpre2 S (s ≫ z1map)))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) (hpre2 S (s ≫ z1map))).symm) := by
    refine ⟨(CategoryTheory.Pseudofunctor.ofPresheafMapComp _ _).symm ≪≫
      eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap ((Category.assoc _ _ _).trans
        ((congrArg (yoneda.map z1map ≫ ·) hpZeq).trans
          (CategoryTheory.Functor.map_comp yoneda _ _).symm))), ?_, ?_⟩
    · intro S s
      have h1 := compIsoCompInv (yoneda.map z1map ≫ e1.hom) R1.toBase (Opposite.op S) (ULift.up (Discrete.mk s))
      have h2 := eqToIsoComp (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} ((yoneda.map z1map ≫ e1.hom) ≫ R1.toBase)) (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (z1map ≫ pZ))) (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap ((Category.assoc _ _ _).trans ((congrArg (yoneda.map z1map ≫ ·) hpZeq).trans (CategoryTheory.Functor.map_comp yoneda _ _).symm))) (Opposite.op S) (ULift.up (Discrete.mk s))
      refine (CategoryTheory.Cat.Hom₂.comp_app _ _ _).trans ?_
      rw [Iso.symm_hom, h1, h2]; exact Category.id_comp _
    · intro S s
      have h1 := eqToIsoCompInv (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} ((yoneda.map z1map ≫ e1.hom) ≫ R1.toBase)) (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (z1map ≫ pZ))) (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap ((Category.assoc _ _ _).trans ((congrArg (yoneda.map z1map ≫ ·) hpZeq).trans (CategoryTheory.Functor.map_comp yoneda _ _).symm))) (Opposite.op S) (ULift.up (Discrete.mk s))
      have h2 := compIsoComp (yoneda.map z1map ≫ e1.hom) R1.toBase (Opposite.op S) (ULift.up (Discrete.mk s))
      refine (CategoryTheory.Cat.Hom₂.comp_app _ _ _).trans ?_
      rw [Iso.symm_inv, h1, h2]; exact Category.comp_id _
  choose compP1base compP1baseComp compP1baseCompInv using compP1baseExists
  have compP2srcExists : ∃ e : ofPresheafHom (yoneda.map z2map ≫ e1.hom) ≫
        ofPresheafHom R1.toSource ≅
      ofPresheafHom (yoneda.map (z2map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))),
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) (hpre1 S (s ≫ z2map)))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) (hpre1 S (s ≫ z2map))).symm) := by
    refine ⟨(CategoryTheory.Pseudofunctor.ofPresheafMapComp _ _).symm ≪≫
      eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap ((Category.assoc _ _ _).trans
        ((congrArg (yoneda.map z2map ≫ ·) hζZmap.symm).trans
          (CategoryTheory.Functor.map_comp yoneda _ _).symm))), ?_, ?_⟩
    · intro S s
      have h1 := compIsoCompInv (yoneda.map z2map ≫ e1.hom) R1.toSource (Opposite.op S) (ULift.up (Discrete.mk s))
      have h2 := eqToIsoComp (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} ((yoneda.map z2map ≫ e1.hom) ≫ R1.toSource)) (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (z2map ≫ yoneda.preimage (e1.hom ≫ R1.toSource)))) (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap ((Category.assoc _ _ _).trans ((congrArg (yoneda.map z2map ≫ ·) hζZmap.symm).trans (CategoryTheory.Functor.map_comp yoneda _ _).symm))) (Opposite.op S) (ULift.up (Discrete.mk s))
      refine (CategoryTheory.Cat.Hom₂.comp_app _ _ _).trans ?_
      rw [Iso.symm_hom, h1, h2]; exact Category.id_comp _
    · intro S s
      have h1 := eqToIsoCompInv (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} ((yoneda.map z2map ≫ e1.hom) ≫ R1.toSource)) (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (z2map ≫ yoneda.preimage (e1.hom ≫ R1.toSource)))) (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap ((Category.assoc _ _ _).trans ((congrArg (yoneda.map z2map ≫ ·) hζZmap.symm).trans (CategoryTheory.Functor.map_comp yoneda _ _).symm))) (Opposite.op S) (ULift.up (Discrete.mk s))
      have h2 := compIsoComp (yoneda.map z2map ≫ e1.hom) R1.toSource (Opposite.op S) (ULift.up (Discrete.mk s))
      refine (CategoryTheory.Cat.Hom₂.comp_app _ _ _).trans ?_
      rw [Iso.symm_inv, h1, h2]; exact Category.comp_id _
  choose compP2src compP2srcComp compP2srcCompInv using compP2srcExists
  have compP2baseExists : ∃ e : ofPresheafHom (yoneda.map z2map ≫ e1.hom) ≫
        ofPresheafHom R1.toBase ≅
      ofPresheafHom (yoneda.map (z2map ≫ pZ)),
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) (hpre2 S (s ≫ z2map)))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) (hpre2 S (s ≫ z2map))).symm) := by
    refine ⟨(CategoryTheory.Pseudofunctor.ofPresheafMapComp _ _).symm ≪≫
      eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap ((Category.assoc _ _ _).trans
        ((congrArg (yoneda.map z2map ≫ ·) hpZeq).trans
          (CategoryTheory.Functor.map_comp yoneda _ _).symm))), ?_, ?_⟩
    · intro S s
      have h1 := compIsoCompInv (yoneda.map z2map ≫ e1.hom) R1.toBase (Opposite.op S) (ULift.up (Discrete.mk s))
      have h2 := eqToIsoComp (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} ((yoneda.map z2map ≫ e1.hom) ≫ R1.toBase)) (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (z2map ≫ pZ))) (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap ((Category.assoc _ _ _).trans ((congrArg (yoneda.map z2map ≫ ·) hpZeq).trans (CategoryTheory.Functor.map_comp yoneda _ _).symm))) (Opposite.op S) (ULift.up (Discrete.mk s))
      refine (CategoryTheory.Cat.Hom₂.comp_app _ _ _).trans ?_
      rw [Iso.symm_hom, h1, h2]; exact Category.id_comp _
    · intro S s
      have h1 := eqToIsoCompInv (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} ((yoneda.map z2map ≫ e1.hom) ≫ R1.toBase)) (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (z2map ≫ pZ))) (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap ((Category.assoc _ _ _).trans ((congrArg (yoneda.map z2map ≫ ·) hpZeq).trans (CategoryTheory.Functor.map_comp yoneda _ _).symm))) (Opposite.op S) (ULift.up (Discrete.mk s))
      have h2 := compIsoComp (yoneda.map z2map ≫ e1.hom) R1.toBase (Opposite.op S) (ULift.up (Discrete.mk s))
      refine (CategoryTheory.Cat.Hom₂.comp_app _ _ _).trans ?_
      rw [Iso.symm_inv, h1, h2]; exact Category.comp_id _
  choose compP2base compP2baseComp compP2baseCompInv using compP2baseExists
  have compPXsrcExists : ∃ e : ofPresheafHom (yoneda.map xmap ≫ e0.hom) ≫
        ofPresheafHom R'0.toSource ≅
      ofPresheafHom (yoneda.map (xmap ≫ yoneda.preimage (e0.hom ≫ R'0.toSource))),
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) (hpreX1 S (s ≫ xmap)))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) (hpreX1 S (s ≫ xmap))).symm) := by
    refine ⟨(CategoryTheory.Pseudofunctor.ofPresheafMapComp _ _).symm ≪≫
      eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap ((Category.assoc _ _ _).trans
        ((congrArg (yoneda.map xmap ≫ ·) hσXmap.symm).trans
          (CategoryTheory.Functor.map_comp yoneda _ _).symm))), ?_, ?_⟩
    · intro S s
      have h1 := compIsoCompInv (yoneda.map xmap ≫ e0.hom) R'0.toSource (Opposite.op S) (ULift.up (Discrete.mk s))
      have h2 := eqToIsoComp (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} ((yoneda.map xmap ≫ e0.hom) ≫ R'0.toSource)) (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (xmap ≫ yoneda.preimage (e0.hom ≫ R'0.toSource)))) (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap ((Category.assoc _ _ _).trans ((congrArg (yoneda.map xmap ≫ ·) hσXmap.symm).trans (CategoryTheory.Functor.map_comp yoneda _ _).symm))) (Opposite.op S) (ULift.up (Discrete.mk s))
      refine (CategoryTheory.Cat.Hom₂.comp_app _ _ _).trans ?_
      rw [Iso.symm_hom, h1, h2]; exact Category.id_comp _
    · intro S s
      have h1 := eqToIsoCompInv (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} ((yoneda.map xmap ≫ e0.hom) ≫ R'0.toSource)) (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (xmap ≫ yoneda.preimage (e0.hom ≫ R'0.toSource)))) (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap ((Category.assoc _ _ _).trans ((congrArg (yoneda.map xmap ≫ ·) hσXmap.symm).trans (CategoryTheory.Functor.map_comp yoneda _ _).symm))) (Opposite.op S) (ULift.up (Discrete.mk s))
      have h2 := compIsoComp (yoneda.map xmap ≫ e0.hom) R'0.toSource (Opposite.op S) (ULift.up (Discrete.mk s))
      refine (CategoryTheory.Cat.Hom₂.comp_app _ _ _).trans ?_
      rw [Iso.symm_inv, h1, h2]; exact Category.comp_id _
  choose compPXsrc compPXsrcComp compPXsrcCompInv using compPXsrcExists
  have compPXbaseExists : ∃ e : ofPresheafHom (yoneda.map xmap ≫ e0.hom) ≫
        ofPresheafHom R'0.toBase ≅
      ofPresheafHom (yoneda.map (xmap ≫ t'X)),
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) (hpreX2 S (s ≫ xmap)))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) (hpreX2 S (s ≫ xmap))).symm) := by
    refine ⟨(CategoryTheory.Pseudofunctor.ofPresheafMapComp _ _).symm ≪≫
      eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap ((Category.assoc _ _ _).trans
        ((congrArg (yoneda.map xmap ≫ ·) ht'Xeq).trans
          (CategoryTheory.Functor.map_comp yoneda _ _).symm))), ?_, ?_⟩
    · intro S s
      have h1 := compIsoCompInv (yoneda.map xmap ≫ e0.hom) R'0.toBase (Opposite.op S) (ULift.up (Discrete.mk s))
      have h2 := eqToIsoComp (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} ((yoneda.map xmap ≫ e0.hom) ≫ R'0.toBase)) (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (xmap ≫ t'X))) (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap ((Category.assoc _ _ _).trans ((congrArg (yoneda.map xmap ≫ ·) ht'Xeq).trans (CategoryTheory.Functor.map_comp yoneda _ _).symm))) (Opposite.op S) (ULift.up (Discrete.mk s))
      refine (CategoryTheory.Cat.Hom₂.comp_app _ _ _).trans ?_
      rw [Iso.symm_hom, h1, h2]; exact Category.id_comp _
    · intro S s
      have h1 := eqToIsoCompInv (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} ((yoneda.map xmap ≫ e0.hom) ≫ R'0.toBase)) (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (xmap ≫ t'X))) (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap ((Category.assoc _ _ _).trans ((congrArg (yoneda.map xmap ≫ ·) ht'Xeq).trans (CategoryTheory.Functor.map_comp yoneda _ _).symm))) (Opposite.op S) (ULift.up (Discrete.mk s))
      have h2 := compIsoComp (yoneda.map xmap ≫ e0.hom) R'0.toBase (Opposite.op S) (ULift.up (Discrete.mk s))
      refine (CategoryTheory.Cat.Hom₂.comp_app _ _ _).trans ?_
      rw [Iso.symm_inv, h1, h2]; exact Category.comp_id _
  choose compPXbase compPXbaseComp compPXbaseCompInv using compPXbaseExists
  have probeWL1 : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      ((((ofPresheafHom (yoneda.map z1map ≫ e1.hom)) ◁ᵢ βraw1).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        ((βraw1.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk (e1.hom.app (Opposite.op S) (s ≫ z1map))))) := by
    intro S s
    rfl
  have probeWL1inv : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      ((((ofPresheafHom (yoneda.map z1map ≫ e1.hom)) ◁ᵢ βraw1).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        ((βraw1.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk (e1.hom.app (Opposite.op S) (s ≫ z1map))))) := by
    intro S s
    rfl
  have probeWP1srcInv : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      ((((compP1src) ▷ᵢ v').inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        (v'.app ⟨Opposite.op S⟩).toFunctor.map (((compP1src).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) := by
    intro S s
    rfl
  have probeWP1srcHom : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      ((((compP1src) ▷ᵢ v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        (v'.app ⟨Opposite.op S⟩).toFunctor.map (((compP1src).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) := by
    intro S s
    rfl
  have probeWP1baseHom : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      ((((compP1base) ▷ᵢ tUstack).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        (tUstack.app ⟨Opposite.op S⟩).toFunctor.map (((compP1base).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) := by
    intro S s
    rfl
  have probeWP1baseInv : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      ((((compP1base) ▷ᵢ tUstack).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        (tUstack.app ⟨Opposite.op S⟩).toFunctor.map (((compP1base).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) := by
    intro S s
    rfl
  have probeWα1hom : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      (((α_ (ofPresheafHom (yoneda.map z1map ≫ e1.hom)) (ofPresheafHom R1.toSource) v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) = 𝟙 _ := by
    intro S s
    rfl
  have probeWα1inv : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      (((α_ (ofPresheafHom (yoneda.map z1map ≫ e1.hom)) (ofPresheafHom R1.toBase) tUstack).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) = 𝟙 _ := by
    intro S s
    rfl
  have probeWα1hom2 : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      (((α_ (ofPresheafHom (yoneda.map z1map ≫ e1.hom)) (ofPresheafHom R1.toBase) tUstack).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) = 𝟙 _ := by
    intro S s
    rfl
  have probeWα1inv2 : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      (((α_ (ofPresheafHom (yoneda.map z1map ≫ e1.hom)) (ofPresheafHom R1.toSource) v').inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) = 𝟙 _ := by
    intro S s
    rfl
  have probeWP2srcInv : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      ((((compP2src) ▷ᵢ v').inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        (v'.app ⟨Opposite.op S⟩).toFunctor.map (((compP2src).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) := by
    intro S s
    rfl
  have probeWL2 : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      ((((ofPresheafHom (yoneda.map z2map ≫ e1.hom)) ◁ᵢ βraw1).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        ((βraw1.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk (e1.hom.app (Opposite.op S) (s ≫ z2map))))) := by
    intro S s
    rfl
  have probeWP2baseHom : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      ((((compP2base) ▷ᵢ tUstack).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        (tUstack.app ⟨Opposite.op S⟩).toFunctor.map (((compP2base).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) := by
    intro S s
    rfl
  have probeWα2hom : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      (((α_ (ofPresheafHom (yoneda.map z2map ≫ e1.hom)) (ofPresheafHom R1.toSource) v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) = 𝟙 _ := by
    intro S s
    rfl
  have probeWα2inv : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      (((α_ (ofPresheafHom (yoneda.map z2map ≫ e1.hom)) (ofPresheafHom R1.toBase) tUstack).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) = 𝟙 _ := by
    intro S s
    rfl
  have probeWPXsrcInv : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      ((((compPXsrc) ▷ᵢ v').inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        (v'.app ⟨Opposite.op S⟩).toFunctor.map (((compPXsrc).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) := by
    intro S s
    rfl
  have probeWLX : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      ((((ofPresheafHom (yoneda.map xmap ≫ e0.hom)) ◁ᵢ βraw0).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        ((βraw0.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk (e0.hom.app (Opposite.op S) (s ≫ xmap))))) := by
    intro S s
    rfl
  have probeWPXbaseHom : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      ((((compPXbase) ▷ᵢ v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        (v'.app ⟨Opposite.op S⟩).toFunctor.map (((compPXbase).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) := by
    intro S s
    rfl
  have probeWαXhom : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      (((α_ (ofPresheafHom (yoneda.map xmap ≫ e0.hom)) (ofPresheafHom R'0.toSource) v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) = 𝟙 _ := by
    intro S s
    rfl
  have probeWαXinv : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      (((α_ (ofPresheafHom (yoneda.map xmap ≫ e0.hom)) (ofPresheafHom R'0.toBase) v').inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) = 𝟙 _ := by
    intro S s
    rfl
  have β1Exists : ∃ e : ofPresheafHom (yoneda.map (z1map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) ≫ v' ≅
        ofPresheafHom (yoneda.map (z1map ≫ pZ)) ≫ tUstack,
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (hC1fst S (s ≫ z1map)).symm) ≫
            (R1.objOf (e1.hom.app (Opposite.op S) (s ≫ z1map))).iso.hom ≫
            eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj
              (hC1snd S (s ≫ z1map)))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj
              (hC1snd S (s ≫ z1map)).symm) ≫
            (R1.objOf (e1.hom.app (Opposite.op S) (s ≫ z1map))).iso.inv ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (hC1fst S (s ≫ z1map)))) := by
    refine ⟨(Bicategory.whiskerRightIso compP1src v').symm ≪≫
        (α_ (ofPresheafHom (yoneda.map z1map ≫ e1.hom)) (ofPresheafHom R1.toSource) v') ≪≫
        Bicategory.whiskerLeftIso (ofPresheafHom (yoneda.map z1map ≫ e1.hom)) βraw1 ≪≫
        (α_ (ofPresheafHom (yoneda.map z1map ≫ e1.hom)) (ofPresheafHom R1.toBase) tUstack).symm ≪≫
        Bicategory.whiskerRightIso compP1base tUstack, ?_, ?_⟩
    · intro S s
      have hsplit : (((Bicategory.whiskerRightIso compP1src v').symm ≪≫
          (α_ (ofPresheafHom (yoneda.map z1map ≫ e1.hom)) (ofPresheafHom R1.toSource) v') ≪≫
          Bicategory.whiskerLeftIso (ofPresheafHom (yoneda.map z1map ≫ e1.hom)) βraw1 ≪≫
          (α_ (ofPresheafHom (yoneda.map z1map ≫ e1.hom)) (ofPresheafHom R1.toBase) tUstack).symm ≪≫
          Bicategory.whiskerRightIso compP1base tUstack).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s)) =
          ((((compP1src) ▷ᵢ v').symm.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
          (((α_ (ofPresheafHom (yoneda.map z1map ≫ e1.hom)) (ofPresheafHom R1.toSource) v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
          ((((ofPresheafHom (yoneda.map z1map ≫ e1.hom)) ◁ᵢ βraw1).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
          ((((α_ (ofPresheafHom (yoneda.map z1map ≫ e1.hom)) (ofPresheafHom R1.toBase) tUstack).symm).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
          (((compP1base ▷ᵢ tUstack).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) := rfl
      refine hsplit.trans ?_
      simp only [Iso.symm_hom, probeWP1srcInv, probeWL1, probeWP1baseHom, probeWα1hom, probeWα1inv, compP1srcCompInv, compP1baseComp, βraw1Comp, eqToHom_trans, Category.id_comp, Category.comp_id, Category.assoc]; erw [mapEqToHom, mapEqToHom, Category.id_comp, Category.id_comp, Category.id_comp (eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (congrArg (fun m => ULift.up (Discrete.mk m)) (hpre2 S (s ≫ z1map))))), Category.assoc (R1.objOf (e1.hom.app (Opposite.op S) (s ≫ z1map))).iso.hom (eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S (e1.hom.app (Opposite.op S) (s ≫ z1map))))) (eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (congrArg (fun m => ULift.up (Discrete.mk m)) (hpre2 S (s ≫ z1map))))), eqToHom_trans]; try exact rfl
    · intro S s
      have hsplit : (((Bicategory.whiskerRightIso compP1src v').symm ≪≫
          (α_ (ofPresheafHom (yoneda.map z1map ≫ e1.hom)) (ofPresheafHom R1.toSource) v') ≪≫
          Bicategory.whiskerLeftIso (ofPresheafHom (yoneda.map z1map ≫ e1.hom)) βraw1 ≪≫
          (α_ (ofPresheafHom (yoneda.map z1map ≫ e1.hom)) (ofPresheafHom R1.toBase) tUstack).symm ≪≫
          Bicategory.whiskerRightIso compP1base tUstack).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s)) =
          ((((((((compP1base ▷ᵢ tUstack)).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫ (((((((α_ (ofPresheafHom (yoneda.map z1map ≫ e1.hom)) (ofPresheafHom R1.toBase) tUstack).symm)))).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s)))) ≫ (((((ofPresheafHom (yoneda.map z1map ≫ e1.hom)) ◁ᵢ βraw1)).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s)))) ≫ ((((α_ (ofPresheafHom (yoneda.map z1map ≫ e1.hom)) (ofPresheafHom R1.toSource) v')).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s)))) ≫ (((((((compP1src) ▷ᵢ v').symm))).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s)))) := rfl
      refine hsplit.trans ?_
      simp only [Iso.symm_inv, probeWP1baseInv, probeWL1inv, probeWP1srcHom, probeWα1hom2, probeWα1inv2, compP1baseCompInv, compP1srcComp, βraw1CompInv, eqToHom_trans, Category.id_comp, Category.comp_id, Category.assoc]; erw [mapEqToHom, mapEqToHom, Category.comp_id, Category.comp_id, Category.assoc (eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj ((congrArg (fun m => ULift.up (Discrete.mk m)) (hpre2 S (s ≫ z1map))).symm))) ((eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S (e1.hom.app (Opposite.op S) (s ≫ z1map))).symm)) ≫ (R1.objOf (e1.hom.app (Opposite.op S) (s ≫ z1map))).iso.inv ≫ (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj1 S (e1.hom.app (Opposite.op S) (s ≫ z1map)))))) (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (congrArg (fun m => ULift.up (Discrete.mk m)) (hpre1 S (s ≫ z1map))))), Category.assoc (eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S (e1.hom.app (Opposite.op S) (s ≫ z1map))).symm)) ((R1.objOf (e1.hom.app (Opposite.op S) (s ≫ z1map))).iso.inv ≫ (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj1 S (e1.hom.app (Opposite.op S) (s ≫ z1map)))))) (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (congrArg (fun m => ULift.up (Discrete.mk m)) (hpre1 S (s ≫ z1map))))), Category.assoc (R1.objOf (e1.hom.app (Opposite.op S) (s ≫ z1map))).iso.inv (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj1 S (e1.hom.app (Opposite.op S) (s ≫ z1map))))) (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (congrArg (fun m => ULift.up (Discrete.mk m)) (hpre1 S (s ≫ z1map))))), eqToHom_trans, ←Category.assoc (eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj ((congrArg (fun m => ULift.up (Discrete.mk m)) (hpre2 S (s ≫ z1map))).symm))) (eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S (e1.hom.app (Opposite.op S) (s ≫ z1map))).symm)) ((R1.objOf (e1.hom.app (Opposite.op S) (s ≫ z1map))).iso.inv ≫ (eqToHom (Eq.trans (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj1 S (e1.hom.app (Opposite.op S) (s ≫ z1map)))) (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (congrArg (fun m => ULift.up (Discrete.mk m)) (hpre1 S (s ≫ z1map))))))), eqToHom_trans]; try exact rfl
  choose β1 β1Comp β1CompInv using β1Exists
  have β2Exists : ∃ e : ofPresheafHom (yoneda.map (z2map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) ≫ v' ≅
        ofPresheafHom (yoneda.map (z2map ≫ pZ)) ≫ tUstack,
      ∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (hC1fst S (s ≫ z2map)).symm) ≫
            (R1.objOf (e1.hom.app (Opposite.op S) (s ≫ z2map))).iso.hom ≫
            eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj
              (hC1snd S (s ≫ z2map))) := by
    refine ⟨(Bicategory.whiskerRightIso compP2src v').symm ≪≫
        (α_ (ofPresheafHom (yoneda.map z2map ≫ e1.hom)) (ofPresheafHom R1.toSource) v') ≪≫
        Bicategory.whiskerLeftIso (ofPresheafHom (yoneda.map z2map ≫ e1.hom)) βraw1 ≪≫
        (α_ (ofPresheafHom (yoneda.map z2map ≫ e1.hom)) (ofPresheafHom R1.toBase) tUstack).symm ≪≫
        Bicategory.whiskerRightIso compP2base tUstack, ?_⟩
    intro S s
    have hsplit : (((Bicategory.whiskerRightIso compP2src v').symm ≪≫
        (α_ (ofPresheafHom (yoneda.map z2map ≫ e1.hom)) (ofPresheafHom R1.toSource) v') ≪≫
        Bicategory.whiskerLeftIso (ofPresheafHom (yoneda.map z2map ≫ e1.hom)) βraw1 ≪≫
        (α_ (ofPresheafHom (yoneda.map z2map ≫ e1.hom)) (ofPresheafHom R1.toBase) tUstack).symm ≪≫
        Bicategory.whiskerRightIso compP2base tUstack).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s)) =
        ((((compP2src) ▷ᵢ v').symm.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
        (((α_ (ofPresheafHom (yoneda.map z2map ≫ e1.hom)) (ofPresheafHom R1.toSource) v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
        ((((ofPresheafHom (yoneda.map z2map ≫ e1.hom)) ◁ᵢ βraw1).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
        ((((α_ (ofPresheafHom (yoneda.map z2map ≫ e1.hom)) (ofPresheafHom R1.toBase) tUstack).symm).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
        (((compP2base ▷ᵢ tUstack).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) := rfl
    refine hsplit.trans ?_
    simp only [Iso.symm_hom, probeWP2srcInv, probeWL2, probeWP2baseHom, probeWα2hom, probeWα2inv, compP2srcCompInv, compP2baseComp, βraw1Comp, eqToHom_trans, Category.id_comp, Category.comp_id, Category.assoc]; erw [mapEqToHom, mapEqToHom, Category.id_comp, Category.id_comp, Category.id_comp (eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (congrArg (fun m => ULift.up (Discrete.mk m)) (hpre2 S (s ≫ z2map))))), Category.assoc (R1.objOf (e1.hom.app (Opposite.op S) (s ≫ z2map))).iso.hom (eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S (e1.hom.app (Opposite.op S) (s ≫ z2map))))) (eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (congrArg (fun m => ULift.up (Discrete.mk m)) (hpre2 S (s ≫ z2map))))), eqToHom_trans]; try exact rfl
  choose β2 β2Comp using β2Exists
  have κ0Exists : ∃ e : ofPresheafHom (yoneda.map (xmap ≫ yoneda.preimage (e0.hom ≫ R'0.toSource))) ≫ v' ≅
        ofPresheafHom (yoneda.map (xmap ≫ t'X)) ≫ v',
      ∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (hCXfst S (s ≫ xmap)).symm) ≫
            (R'0.objOf (e0.hom.app (Opposite.op S) (s ≫ xmap))).iso.hom ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (hCXsnd S (s ≫ xmap))) := by
    refine ⟨(Bicategory.whiskerRightIso compPXsrc v').symm ≪≫
        (α_ (ofPresheafHom (yoneda.map xmap ≫ e0.hom)) (ofPresheafHom R'0.toSource) v') ≪≫
        Bicategory.whiskerLeftIso (ofPresheafHom (yoneda.map xmap ≫ e0.hom)) βraw0 ≪≫
        (α_ (ofPresheafHom (yoneda.map xmap ≫ e0.hom)) (ofPresheafHom R'0.toBase) v').symm ≪≫
        Bicategory.whiskerRightIso compPXbase v', ?_⟩
    intro S s
    have hsplit : (((Bicategory.whiskerRightIso compPXsrc v').symm ≪≫
        (α_ (ofPresheafHom (yoneda.map xmap ≫ e0.hom)) (ofPresheafHom R'0.toSource) v') ≪≫
        Bicategory.whiskerLeftIso (ofPresheafHom (yoneda.map xmap ≫ e0.hom)) βraw0 ≪≫
        (α_ (ofPresheafHom (yoneda.map xmap ≫ e0.hom)) (ofPresheafHom R'0.toBase) v').symm ≪≫
        Bicategory.whiskerRightIso compPXbase v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s)) =
        ((((compPXsrc) ▷ᵢ v').symm.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
        (((α_ (ofPresheafHom (yoneda.map xmap ≫ e0.hom)) (ofPresheafHom R'0.toSource) v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
        ((((ofPresheafHom (yoneda.map xmap ≫ e0.hom)) ◁ᵢ βraw0).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
        ((((α_ (ofPresheafHom (yoneda.map xmap ≫ e0.hom)) (ofPresheafHom R'0.toBase) v').symm).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
        (((compPXbase ▷ᵢ v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) := rfl
    refine hsplit.trans ?_
    simp only [Iso.symm_hom, probeWPXsrcInv, probeWLX, probeWPXbaseHom, probeWαXhom, probeWαXinv, compPXsrcCompInv, compPXbaseComp, βraw0Comp, eqToHom_trans, Category.id_comp, Category.comp_id, Category.assoc]; erw [mapEqToHom, mapEqToHom, Category.id_comp, Category.id_comp, Category.id_comp (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (congrArg (fun m => ULift.up (Discrete.mk m)) (hpreX2 S (s ≫ xmap))))), Category.assoc (R'0.objOf (e0.hom.app (Opposite.op S) (s ≫ xmap))).iso.hom (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj0 S (e0.hom.app (Opposite.op S) (s ≫ xmap))))) (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (congrArg (fun m => ULift.up (Discrete.mk m)) (hpreX2 S (s ≫ xmap))))), eqToHom_trans]; try exact rfl
  choose κ0 κ0Comp using κ0Exists
  have hsζ1 : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      s ≫ (z1map ≫ yoneda.preimage (e1.hom ≫ R1.toSource)) =
        s ≫ (xmap ≫ yoneda.preimage (e0.hom ≫ R'0.toSource)) :=
    fun S s => congrArg (s ≫ ·) hζ1
  have hsζ2 : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      s ≫ (z2map ≫ yoneda.preimage (e1.hom ≫ R1.toSource)) = s ≫ (xmap ≫ t'X) :=
    fun S s => congrArg (s ≫ ·) hζ2
  have probeWeqζ1 : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      (((Bicategory.whiskerRightIso
        (eqToIso (show ofPresheafHom (yoneda.map (z1map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) =
            ofPresheafHom (yoneda.map (xmap ≫ yoneda.preimage (e0.hom ≫ R'0.toSource))) from
          congrArg CategoryTheory.Pseudofunctor.ofPresheafMap (congrArg yoneda.map hζ1))) v').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        (v'.app ⟨Opposite.op S⟩).toFunctor.map (((eqToIso (show ofPresheafHom (yoneda.map (z1map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) =
            ofPresheafHom (yoneda.map (xmap ≫ yoneda.preimage (e0.hom ≫ R'0.toSource))) from
          congrArg CategoryTheory.Pseudofunctor.ofPresheafMap (congrArg yoneda.map hζ1))).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) := by
    intro S s
    rfl
  have probeWeqζ2inv : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      (((Bicategory.whiskerRightIso
        (eqToIso (show ofPresheafHom (yoneda.map (z2map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) =
            ofPresheafHom (yoneda.map (xmap ≫ t'X)) from
          congrArg CategoryTheory.Pseudofunctor.ofPresheafMap (congrArg yoneda.map hζ2))) v').inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        (v'.app ⟨Opposite.op S⟩).toFunctor.map (((eqToIso (show ofPresheafHom (yoneda.map (z2map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) =
            ofPresheafHom (yoneda.map (xmap ≫ t'X)) from
          congrArg CategoryTheory.Pseudofunctor.ofPresheafMap (congrArg yoneda.map hζ2))).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) := by
    intro S s
    rfl
  have eqζ1Exists : ∃ e : ofPresheafHom (yoneda.map (z1map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) ≫ v' ≅
        ofPresheafHom (yoneda.map (xmap ≫ yoneda.preimage (e0.hom ≫ R'0.toSource))) ≫ v',
      ∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ1 S s))) := by
    refine ⟨Bicategory.whiskerRightIso
      (eqToIso (show ofPresheafHom (yoneda.map (z1map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) =
          ofPresheafHom (yoneda.map (xmap ≫ yoneda.preimage (e0.hom ≫ R'0.toSource))) from
        congrArg CategoryTheory.Pseudofunctor.ofPresheafMap (congrArg yoneda.map hζ1))) v', ?_⟩
    intro S s
    rw [probeWeqζ1 S s]; erw [eqToIsoComp]; exact mapEqToHom _ _
  choose eqζ1iso eqζ1Comp using eqζ1Exists
  have eqζ2Exists : ∃ e : ofPresheafHom (yoneda.map (z2map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) ≫ v' ≅
        ofPresheafHom (yoneda.map (xmap ≫ t'X)) ≫ v',
      ∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ2 S s)).symm) := by
    refine ⟨Bicategory.whiskerRightIso
      (eqToIso (show ofPresheafHom (yoneda.map (z2map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) =
          ofPresheafHom (yoneda.map (xmap ≫ t'X)) from
        congrArg CategoryTheory.Pseudofunctor.ofPresheafMap (congrArg yoneda.map hζ2))) v', ?_⟩
    intro S s
    rw [probeWeqζ2inv S s]; erw [eqToIsoCompInv]; exact mapEqToHom _ _
  choose eqζ2iso eqζ2CompInv using eqζ2Exists
  exact ⟨β1, β2, κ0, eqζ1iso, eqζ2iso, hC1fst, hC1snd, hCXfst, hCXsnd, hsζ1, hsζ2, hTi, β1Comp, β1CompInv, β2Comp, κ0Comp, eqζ1Comp, eqζ2CompInv⟩

/-- Auxiliary: the comparison isomorphism `θ` for the chart pullback `PV`, with its
pointwise component formula. -/
private theorem graphClosed_factors
    (W' W : StackInGroupoids.{u}) (V' V : Scheme.{u})
    (v' : StackInGroupoids.Hom (schemeStack V') W')
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (g : StackInGroupoids.Hom W' W)
    (R : SpaceRep g v)
    (π' : StackInGroupoids.Hom
      (TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheaf
        ⟨R.space, R.isAlgebraicSpace.isSheaf⟩) W')
    (π : EtalePresentation R.space)
    (tUstack : StackInGroupoids.Hom (schemeStack π.U) W')
    (htUstack : tUstack = (ofPresheafHom π.a).vcomp π')
    (Z : Scheme.{u}) (pZ : Z ⟶ π.U)
    (R1 : SpaceRep v' tUstack) (e1 : yoneda.obj Z ≅ R1.space)
    (hpZeq : e1.hom ≫ R1.toBase = yoneda.map pZ)
    (X' : Scheme.{u}) (R'0 : SpaceRep v' v') (e0 : yoneda.obj X' ≅ R'0.space)
    (t'X : X' ⟶ V') (ht'Xeq : e0.hom ≫ R'0.toBase = yoneda.map t'X)
    (PV : Scheme.{u}) (z1map z2map : PV ⟶ Z) (xmap : PV ⟶ X')
    (hζ1 : z1map ≫ yoneda.preimage (e1.hom ≫ R1.toSource) =
      xmap ≫ yoneda.preimage (e0.hom ≫ R'0.toSource))
    (hζ2 : z2map ≫ yoneda.preimage (e1.hom ≫ R1.toSource) = xmap ≫ t'X)
    (βraw1 : ofPresheafHom R1.toSource ≫ v' ≅ ofPresheafHom R1.toBase ≫ tUstack)
    (βraw0 : ofPresheafHom R'0.toSource ≫ v' ≅ ofPresheafHom R'0.toBase ≫ v')
    (hSrcObj1 : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      (R1.objOf q).fst = ULift.up (Discrete.mk (R1.toSource.app (Opposite.op S) q)))
    (hBaseObj1 : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      (R1.objOf q).snd = ULift.up (Discrete.mk (R1.toBase.app (Opposite.op S) q)))
    (hSrcObj0 : ∀ (S : Scheme.{u}) (q : R'0.space.obj (Opposite.op S)),
      (R'0.objOf q).fst = ULift.up (Discrete.mk (R'0.toSource.app (Opposite.op S) q)))
    (hBaseObj0 : ∀ (S : Scheme.{u}) (q : R'0.space.obj (Opposite.op S)),
      (R'0.objOf q).snd = ULift.up (Discrete.mk (R'0.toBase.app (Opposite.op S) q)))
    (βraw1Comp : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      ((βraw1.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
        eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj1 S q).symm) ≫
          (R1.objOf q).iso.hom ≫
          eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S q)))
    (βraw1CompInv : ∀ (S : Scheme.{u}) (q : R1.space.obj (Opposite.op S)),
      ((βraw1.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
        eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj1 S q).symm) ≫
          (R1.objOf q).iso.inv ≫
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj1 S q)))
    (βraw0Comp : ∀ (S : Scheme.{u}) (q : R'0.space.obj (Opposite.op S)),
      ((βraw0.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk q))) =
        eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hSrcObj0 S q).symm) ≫
          (R'0.objOf q).iso.hom ≫
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hBaseObj0 S q))) :
    ∃ (β1 : ofPresheafHom (yoneda.map (z1map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) ≫ v' ≅
        ofPresheafHom (yoneda.map (z1map ≫ pZ)) ≫ tUstack)
      (β2 : ofPresheafHom (yoneda.map (z2map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) ≫ v' ≅
        ofPresheafHom (yoneda.map (z2map ≫ pZ)) ≫ tUstack)
      (κ0 : ofPresheafHom (yoneda.map (xmap ≫ yoneda.preimage (e0.hom ≫ R'0.toSource))) ≫ v' ≅
        ofPresheafHom (yoneda.map (xmap ≫ t'X)) ≫ v')
      (eqζ1iso : ofPresheafHom (yoneda.map (z1map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) ≫ v' ≅
        ofPresheafHom (yoneda.map (xmap ≫ yoneda.preimage (e0.hom ≫ R'0.toSource))) ≫ v')
      (eqζ2iso : ofPresheafHom (yoneda.map (z2map ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) ≫ v' ≅
        ofPresheafHom (yoneda.map (xmap ≫ t'X)) ≫ v')
      (isoA1 : ofPresheafHom (yoneda.map (z1map ≫ pZ) ≫ π.a) ≫ π' ≅
        ofPresheafHom (yoneda.map (z1map ≫ pZ)) ≫ tUstack)
      (isoA2 : ofPresheafHom (yoneda.map (z2map ≫ pZ) ≫ π.a) ≫ π' ≅
        ofPresheafHom (yoneda.map (z2map ≫ pZ)) ≫ tUstack)
      (hC1fst : ∀ (S : Scheme.{u}) (z : S ⟶ Z),
        (R1.objOf (e1.hom.app (Opposite.op S) z)).fst =
          ULift.up (Discrete.mk (z ≫ yoneda.preimage (e1.hom ≫ R1.toSource))))
      (hC1snd : ∀ (S : Scheme.{u}) (z : S ⟶ Z),
        (R1.objOf (e1.hom.app (Opposite.op S) z)).snd =
          ULift.up (Discrete.mk (z ≫ pZ)))
      (hCXfst : ∀ (S : Scheme.{u}) (x : S ⟶ X'),
        (R'0.objOf (e0.hom.app (Opposite.op S) x)).fst =
          ULift.up (Discrete.mk (x ≫ yoneda.preimage (e0.hom ≫ R'0.toSource))))
      (hCXsnd : ∀ (S : Scheme.{u}) (x : S ⟶ X'),
        (R'0.objOf (e0.hom.app (Opposite.op S) x)).snd =
          ULift.up (Discrete.mk (x ≫ t'X)))
      (hsζ1 : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
        s ≫ (z1map ≫ yoneda.preimage (e1.hom ≫ R1.toSource)) =
          s ≫ (xmap ≫ yoneda.preimage (e0.hom ≫ R'0.toSource)))
      (hsζ2 : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
        s ≫ (z2map ≫ yoneda.preimage (e1.hom ≫ R1.toSource)) = s ≫ (xmap ≫ t'X))
      (hTi : ∀ (S : Scheme.{u}) (m : S ⟶ π.U),
        (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk m)) =
          (π'.app ⟨Opposite.op S⟩).toFunctor.obj
            (ULift.up (Discrete.mk (π.a.app (Opposite.op S) m)))),
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((β1.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hC1fst S (s ≫ z1map)).symm) ≫
            (R1.objOf (e1.hom.app (Opposite.op S) (s ≫ z1map))).iso.hom ≫
            eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hC1snd S (s ≫ z1map)))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((β1.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hC1snd S (s ≫ z1map)).symm) ≫
            (R1.objOf (e1.hom.app (Opposite.op S) (s ≫ z1map))).iso.inv ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hC1fst S (s ≫ z1map)))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((β2.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hC1fst S (s ≫ z2map)).symm) ≫
            (R1.objOf (e1.hom.app (Opposite.op S) (s ≫ z2map))).iso.hom ≫
            eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hC1snd S (s ≫ z2map)))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((κ0.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXfst S (s ≫ xmap)).symm) ≫
            (R'0.objOf (e0.hom.app (Opposite.op S) (s ≫ xmap))).iso.hom ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXsnd S (s ≫ xmap)))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((eqζ1iso.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ1 S s)))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((eqζ2iso.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ2 S s)).symm)) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((isoA1.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (hTi S (s ≫ z1map ≫ pZ)).symm) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((isoA2.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (hTi S (s ≫ z2map ≫ pZ))) := by
  classical
  obtain ⟨β1, β2, κ0, eqζ1iso, eqζ2iso, hC1fst, hC1snd, hCXfst, hCXsnd, hsζ1, hsζ2, hTi, β1Comp, β1CompInv, β2Comp, κ0Comp, eqζ1Comp, eqζ2CompInv⟩ :=
    graphClosed_factorsEarly W' W V' V v' v g R π' π tUstack htUstack Z pZ R1 e1 hpZeq X' R'0 e0 t'X ht'Xeq PV z1map z2map xmap hζ1 hζ2 βraw1 βraw0 hSrcObj1 hBaseObj1 hSrcObj0 hBaseObj0 βraw1Comp βraw1CompInv βraw0Comp
  have eqToIsoComp : ∀ {F G : SchPseudofunctor.{u}} (θ₁ θ₂ : F ⟶ G) (h : θ₁ = θ₂)
      (b : Scheme.{u}ᵒᵖ) (x : F.obj ⟨b⟩),
      ((eqToIso h).hom.as.app ⟨b⟩).toNatTrans.app x =
        eqToHom (congrArg (fun θ => (θ.app ⟨b⟩).toFunctor.obj x) h) := by
    intro F G θ₁ θ₂ h b x
    subst h
    rfl
  have eqToIsoCompInv : ∀ {F G : SchPseudofunctor.{u}} (θ₁ θ₂ : F ⟶ G) (h : θ₁ = θ₂)
      (b : Scheme.{u}ᵒᵖ) (x : F.obj ⟨b⟩),
      ((eqToIso h).inv.as.app ⟨b⟩).toNatTrans.app x =
        eqToHom (congrArg (fun θ => (θ.app ⟨b⟩).toFunctor.obj x) h).symm := by
    intro F G θ₁ θ₂ h b x
    subst h
    rfl
  have mapEqToHom : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
      {X Y : C} (h : X = Y), F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
    intro C D _ _ F X Y h
    subst h
    simp
  have compIsoComp : ∀ {P Q Rr : Scheme.{u}ᵒᵖ ⥤ Type u} (α : P ⟶ Q) (β : Q ⟶ Rr)
      (b : Scheme.{u}ᵒᵖ) (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩),
      ((CategoryTheory.Pseudofunctor.ofPresheafMapComp α β).hom.as.app ⟨b⟩).toNatTrans.app x =
        𝟙 _ := by
    intro P Q Rr α β b x
    rfl
  have compIsoCompInv : ∀ {P Q Rr : Scheme.{u}ᵒᵖ ⥤ Type u} (α : P ⟶ Q) (β : Q ⟶ Rr)
      (b : Scheme.{u}ᵒᵖ) (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩),
      ((CategoryTheory.Pseudofunctor.ofPresheafMapComp α β).inv.as.app ⟨b⟩).toNatTrans.app x =
        𝟙 _ := by
    intro P Q Rr α β b x
    rfl
  have compA1Exists : ∃ e : ofPresheafHom (yoneda.map (z1map ≫ pZ) ≫ π.a) ≅
        ofPresheafHom (yoneda.map (z1map ≫ pZ)) ≫ ofPresheafHom π.a,
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (rfl : ((ofPresheafHom (yoneda.map (z1map ≫ pZ) ≫ π.a)).app
              ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk s)) =
            ((ofPresheafHom (yoneda.map (z1map ≫ pZ)) ≫
              ofPresheafHom π.a).app ⟨Opposite.op S⟩).toFunctor.obj
              (ULift.up (Discrete.mk s)))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (rfl : ((ofPresheafHom (yoneda.map (z1map ≫ pZ)) ≫
              ofPresheafHom π.a).app ⟨Opposite.op S⟩).toFunctor.obj
              (ULift.up (Discrete.mk s)) =
            ((ofPresheafHom (yoneda.map (z1map ≫ pZ) ≫ π.a)).app
              ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk s)))) := by
    refine ⟨CategoryTheory.Pseudofunctor.ofPresheafMapComp _ _, ?_, ?_⟩
    · intro S s
      exact (compIsoComp (yoneda.map (z1map ≫ pZ)) π.a (Opposite.op S) (ULift.up (Discrete.mk s))).trans (eqToHom_refl _ _).symm
    · intro S s
      exact (compIsoCompInv (yoneda.map (z1map ≫ pZ)) π.a (Opposite.op S) (ULift.up (Discrete.mk s))).trans (eqToHom_refl _ _).symm
  choose compA1 compA1Comp compA1CompInv using compA1Exists
  have compA2Exists : ∃ e : ofPresheafHom (yoneda.map (z2map ≫ pZ) ≫ π.a) ≅
        ofPresheafHom (yoneda.map (z2map ≫ pZ)) ≫ ofPresheafHom π.a,
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (rfl : ((ofPresheafHom (yoneda.map (z2map ≫ pZ) ≫ π.a)).app
              ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk s)) =
            ((ofPresheafHom (yoneda.map (z2map ≫ pZ)) ≫
              ofPresheafHom π.a).app ⟨Opposite.op S⟩).toFunctor.obj
              (ULift.up (Discrete.mk s)))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (rfl : ((ofPresheafHom (yoneda.map (z2map ≫ pZ)) ≫
              ofPresheafHom π.a).app ⟨Opposite.op S⟩).toFunctor.obj
              (ULift.up (Discrete.mk s)) =
            ((ofPresheafHom (yoneda.map (z2map ≫ pZ) ≫ π.a)).app
              ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk s)))) := by
    refine ⟨CategoryTheory.Pseudofunctor.ofPresheafMapComp _ _, ?_, ?_⟩
    · intro S s
      exact (compIsoComp (yoneda.map (z2map ≫ pZ)) π.a (Opposite.op S) (ULift.up (Discrete.mk s))).trans (eqToHom_refl _ _).symm
    · intro S s
      exact (compIsoCompInv (yoneda.map (z2map ≫ pZ)) π.a (Opposite.op S) (ULift.up (Discrete.mk s))).trans (eqToHom_refl _ _).symm
  choose compA2 compA2Comp compA2CompInv using compA2Exists
  have probeWA1comp : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      ((((compA1) ▷ᵢ π').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        (π'.app ⟨Opposite.op S⟩).toFunctor.map (((compA1).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) := by
    intro S s
    rfl
  have probeWA1α : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      (((α_ (ofPresheafHom (yoneda.map (z1map ≫ pZ))) (ofPresheafHom π.a) π').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) = 𝟙 _ := by
    intro S s
    rfl
  have probeWA2αinv : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      (((α_ (ofPresheafHom (yoneda.map (z2map ≫ pZ))) (ofPresheafHom π.a) π').inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) = 𝟙 _ := by
    intro S s
    rfl
  have probeWA2compinv : ∀ (S : Scheme.{u}) (s : S ⟶ PV),
      ((((compA2) ▷ᵢ π').inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        (π'.app ⟨Opposite.op S⟩).toFunctor.map (((compA2).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) := by
    intro S s
    rfl
  have isoA1Exists : ∃ e : ofPresheafHom (yoneda.map (z1map ≫ pZ) ≫ π.a) ≫ π' ≅
        ofPresheafHom (yoneda.map (z1map ≫ pZ)) ≫ tUstack,
      ∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (hTi S (s ≫ z1map ≫ pZ)).symm := by
    refine ⟨Bicategory.whiskerRightIso compA1 π' ≪≫
        (α_ (ofPresheafHom (yoneda.map (z1map ≫ pZ))) (ofPresheafHom π.a) π') ≪≫
        Bicategory.whiskerLeftIso _ (eqToIso htUstack.symm), ?_⟩
    intro S s
    have hsplit : (((Bicategory.whiskerRightIso compA1 π') ≪≫
        (α_ (ofPresheafHom (yoneda.map (z1map ≫ pZ))) (ofPresheafHom π.a) π') ≪≫
        Bicategory.whiskerLeftIso (ofPresheafHom (yoneda.map (z1map ≫ pZ))) (eqToIso htUstack.symm)).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s)) =
        ((((compA1) ▷ᵢ π').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
        (((α_ (ofPresheafHom (yoneda.map (z1map ≫ pZ))) (ofPresheafHom π.a) π').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
        ((((ofPresheafHom (yoneda.map (z1map ≫ pZ))) ◁ᵢ (eqToIso htUstack.symm)).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) := rfl
    refine hsplit.trans ?_
    have h1 : ((((compA1) ▷ᵢ π').hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        eqToHom (congrArg (π'.app ⟨Opposite.op S⟩).toFunctor.obj
          (rfl : ((ofPresheafHom (yoneda.map (z1map ≫ pZ) ≫ π.a)).app ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk s)) =
            ((ofPresheafHom (yoneda.map (z1map ≫ pZ)) ≫ ofPresheafHom π.a).app ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk s)))) := by
      rw [probeWA1comp S s, compA1Comp S s]; exact mapEqToHom _ _
    have h3 : ((((ofPresheafHom (yoneda.map (z1map ≫ pZ))) ◁ᵢ (eqToIso htUstack.symm)).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        eqToHom (hTi S (s ≫ z1map ≫ pZ)).symm := by
      exact eqToIsoComp _ _ htUstack.symm (Opposite.op S) (ULift.up (Discrete.mk (s ≫ z1map ≫ pZ)))
    refine (congrArg₂ CategoryStruct.comp h1 (congrArg₂ CategoryStruct.comp (probeWA1α S s) h3)).trans ?_
    erw [Category.id_comp (eqToHom (hTi S (s ≫ z1map ≫ pZ)).symm), eqToHom_trans]; exact rfl
  choose isoA1 isoA1Comp using isoA1Exists
  have transInvApp3 : ∀ {P Q : SchPseudofunctor.{u}} {f g h i : P ⟶ Q} (e1 : f ≅ g) (e2 : g ≅ h) (e3 : h ≅ i)
      (b : Scheme.{u}ᵒᵖ) (x : P.obj ⟨b⟩),
      (((e1 ≪≫ e2 ≪≫ e3).inv.as.app ⟨b⟩).toNatTrans.app x) =
        (((((e3.inv).as.app ⟨b⟩).toNatTrans.app x) ≫ (((e2.inv).as.app ⟨b⟩).toNatTrans.app x)) ≫ (((e1.inv).as.app ⟨b⟩).toNatTrans.app x)) := by
    intro P Q f g h i e1 e2 e3 b x
    rw [Iso.trans_inv, Iso.trans_inv,
      CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
  have htUstack' : tUstack = (ofPresheafHom π.a) ≫ π' := htUstack
  have isoA2Exists : ∃ e : ofPresheafHom (yoneda.map (z2map ≫ pZ) ≫ π.a) ≫ π' ≅
        ofPresheafHom (yoneda.map (z2map ≫ pZ)) ≫ tUstack,
      ∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (hTi S (s ≫ z2map ≫ pZ)) := by
    refine ⟨Bicategory.whiskerRightIso compA2 π' ≪≫
        (α_ (ofPresheafHom (yoneda.map (z2map ≫ pZ))) (ofPresheafHom π.a) π') ≪≫
        Bicategory.whiskerLeftIso _ (eqToIso htUstack'.symm), ?_⟩
    intro S s
    have hsplit : (((Bicategory.whiskerRightIso compA2 π') ≪≫
        (α_ (ofPresheafHom (yoneda.map (z2map ≫ pZ))) (ofPresheafHom π.a) π') ≪≫
        Bicategory.whiskerLeftIso (ofPresheafHom (yoneda.map (z2map ≫ pZ))) (eqToIso htUstack'.symm)).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s)) =
        ((((((ofPresheafHom (yoneda.map (z2map ≫ pZ))) ◁ᵢ (eqToIso htUstack'.symm)).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
        (((α_ (ofPresheafHom (yoneda.map (z2map ≫ pZ))) (ofPresheafHom π.a) π').inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s)))) ≫
        ((((compA2) ▷ᵢ π').inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s)))) := by
      exact transInvApp3 (Bicategory.whiskerRightIso compA2 π')
        (α_ (ofPresheafHom (yoneda.map (z2map ≫ pZ))) (ofPresheafHom π.a) π')
        (Bicategory.whiskerLeftIso (ofPresheafHom (yoneda.map (z2map ≫ pZ)))
          (eqToIso htUstack'.symm)) (Opposite.op S) (ULift.up (Discrete.mk s))
    refine hsplit.trans ?_
    have h3 : ((((ofPresheafHom (yoneda.map (z2map ≫ pZ))) ◁ᵢ (eqToIso htUstack'.symm)).inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        eqToHom (hTi S (s ≫ z2map ≫ pZ)) := by
      exact eqToIsoCompInv _ _ htUstack.symm (Opposite.op S) (ULift.up (Discrete.mk (s ≫ z2map ≫ pZ)))
    have h1 : ((((compA2) ▷ᵢ π').inv.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        eqToHom (congrArg (π'.app ⟨Opposite.op S⟩).toFunctor.obj
          (rfl : ((ofPresheafHom (yoneda.map (z2map ≫ pZ)) ≫ ofPresheafHom π.a).app ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk s)) =
            ((ofPresheafHom (yoneda.map (z2map ≫ pZ) ≫ π.a)).app ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk s)))) := by
      rw [probeWA2compinv S s, compA2CompInv S s]; exact mapEqToHom _ _
    refine (congrArg₂ CategoryStruct.comp (congrArg₂ CategoryStruct.comp h3 (probeWA2αinv S s)) h1).trans ?_
    erw [Category.comp_id (eqToHom (hTi S (s ≫ z2map ≫ pZ))), eqToHom_trans]; exact rfl
  choose isoA2 isoA2CompInv using isoA2Exists
  exact ⟨β1, β2, κ0, eqζ1iso, eqζ2iso, isoA1, isoA2, hC1fst, hC1snd, hCXfst, hCXsnd, hsζ1, hsζ2, hTi, β1Comp, β1CompInv, β2Comp, κ0Comp, eqζ1Comp, eqζ2CompInv, isoA1Comp, isoA2CompInv⟩

/-- Comparison of the base-changed graph with the chart pullback `PV`: after the
finite cover classified by `finite_sections_classify_lifts` for the
finite-representable first projection `π'`, factoring through the graph is the
same as lifting to `PV` and equalizing the two sections. -/
@[blueprint "graph_closed_factor_iff"]
theorem graphClosed_factor_iff
    (W' W : StackInGroupoids.{u})
    (V' V : Scheme.{u})
    (v' : StackInGroupoids.Hom (schemeStack V') W')
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (g : StackInGroupoids.Hom W' W)
    (R : SpaceRep g v)
    (π' : StackInGroupoids.Hom
      (TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheaf
        ⟨R.space, R.isAlgebraicSpace.isSheaf⟩) W')
    (hπ'fin : IsRepresentableWith
      (fun {F : SchemePresheaf.{u}} {T : Scheme.{u}} (q : F ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q) π')
    (π : EtalePresentation R.space)
    (tUstack : StackInGroupoids.Hom (schemeStack π.U) W')
    (htUstack : tUstack = (ofPresheafHom π.a).vcomp π')
    (RU : Scheme.{u}) (tU sU : RU ⟶ π.U)
    (hpbRU : IsPullback (yoneda.map tU) (yoneda.map sU) π.a π.a)
    (gU : π.U ⟶ V) (hgUmap : yoneda.map gU = π.a ≫ R.toBase)
    (Z : Scheme.{u}) (pZ : Z ⟶ π.U)
    (R1 : SpaceRep v' tUstack) (e1 : yoneda.obj Z ≅ R1.space)
    (hpZeq : e1.hom ≫ R1.toBase = yoneda.map pZ)
    (X' : Scheme.{u}) (R'0 : SpaceRep v' v') (e0 : yoneda.obj X' ≅ R'0.space)
    (t'X : X' ⟶ V') (ht'Xeq : e0.hom ≫ R'0.toBase = yoneda.map t'X)
    (ZV : Scheme.{u}) (z1Z z2Z : ZV ⟶ Z)
    (hZV : IsPullback z1Z z2Z (pZ ≫ gU) (pZ ≫ gU))
    (L : ZV ⟶ Limits.pullback gU gU)
    (hLfst : L ≫ Limits.pullback.fst gU gU = z1Z ≫ pZ)
    (hLsnd : L ≫ Limits.pullback.snd gU gU = z2Z ≫ pZ)
    (j : RU ⟶ Limits.pullback gU gU)
    (hjfst : j ≫ Limits.pullback.fst gU gU = tU)
    (hjsnd : j ≫ Limits.pullback.snd gU gU = sU)
    (PV : Scheme.{u}) (pV : PV ⟶ ZV) (z1map z2map : PV ⟶ Z) (xmap : PV ⟶ X')
    (hpV1 : pV ≫ z1Z = z1map) (hpV2 : pV ≫ z2Z = z2map)
    (hζ1 : z1map ≫ yoneda.preimage (e1.hom ≫ R1.toSource) =
      xmap ≫ yoneda.preimage (e0.hom ≫ R'0.toSource))
    (hζ2 : z2map ≫ yoneda.preimage (e1.hom ≫ R1.toSource) = xmap ≫ t'X)
    (hPVpb : IsPullback pV xmap
      (Limits.prod.lift (z1Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource))
        (z2Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource)))
      (Limits.prod.lift (yoneda.preimage (e0.hom ≫ R'0.toSource)) t'X)) :
    ∃ (U0 : Scheme.{u}) (φ : U0 ⟶ PV) (_hφ : IsFinite φ) (g₁ g₂ : PV ⟶ U0),
      g₁ ≫ φ = 𝟙 PV ∧ g₂ ≫ φ = 𝟙 PV ∧
      ∀ (S : Scheme.{u}) (f : S ⟶ ZV),
        (∃ a : S ⟶ Limits.pullback L j, a ≫ Limits.pullback.fst L j = f) ↔
        (∃ s : S ⟶ PV, s ≫ pV = f ∧ s ≫ g₁ = s ≫ g₂) := by
  classical
  -- Probe haves.
  have hReq : ∀ (S : Scheme.{u}) (f : S ⟶ ZV),
      (∃ a : S ⟶ Limits.pullback L j, a ≫ Limits.pullback.fst L j = f) ↔
        π.a.app (Opposite.op S) (f ≫ z1Z ≫ pZ) =
          π.a.app (Opposite.op S) (f ≫ z2Z ≫ pZ) := by
    intro S f
    constructor
    · rintro ⟨a, ha⟩
      have hcomp : f ≫ L = (a ≫ Limits.pullback.snd L j) ≫ j := by
        calc f ≫ L = a ≫ Limits.pullback.fst L j ≫ L := by rw [← Category.assoc, ha]
          _ = (a ≫ Limits.pullback.snd L j) ≫ j :=
              (congrArg (a ≫ ·) Limits.pullback.condition).trans (Category.assoc _ _ _).symm
      have hf1 : f ≫ z1Z ≫ pZ = (a ≫ Limits.pullback.snd L j) ≫ tU := by
        have h := congrArg (· ≫ Limits.pullback.fst gU gU) hcomp
        simpa only [Category.assoc, hLfst, hjfst] using h
      have hf2 : f ≫ z2Z ≫ pZ = (a ≫ Limits.pullback.snd L j) ≫ sU := by
        have h := congrArg (· ≫ Limits.pullback.snd gU gU) hcomp
        simpa only [Category.assoc, hLsnd, hjsnd] using h
      have hw := congrFun (congrArg (fun α => α.app (Opposite.op S)) hpbRU.w)
        (a ≫ Limits.pullback.snd L j)
      simp only [NatTrans.comp_app] at hw
      rw [hf1, hf2]
      exact hw
    · intro hReqf
      have hcomm : yoneda.map (f ≫ z1Z ≫ pZ) ≫ π.a =
          yoneda.map (f ≫ z2Z ≫ pZ) ≫ π.a := by
        ext b x
        simp only [NatTrans.comp_app]
        change π.a.app b (x ≫ (f ≫ z1Z ≫ pZ)) = π.a.app b (x ≫ (f ≫ z2Z ≫ pZ))
        have hn1 := π.a.naturality_apply x.op
          (show (yoneda.obj π.U).obj (Opposite.op S) from f ≫ z1Z ≫ pZ)
        have hn2 := π.a.naturality_apply x.op
          (show (yoneda.obj π.U).obj (Opposite.op S) from f ≫ z2Z ≫ pZ)
        change π.a.app b (x ≫ (f ≫ z1Z ≫ pZ)) =
          R.space.map x.op (π.a.app (Opposite.op S) (f ≫ z1Z ≫ pZ)) at hn1
        change π.a.app b (x ≫ (f ≫ z2Z ≫ pZ)) =
          R.space.map x.op (π.a.app (Opposite.op S) (f ≫ z2Z ≫ pZ)) at hn2
        rw [hn1, hn2, hReqf]
      set aR : S ⟶ RU := yoneda.preimage
        (hpbRU.lift (yoneda.map (f ≫ z1Z ≫ pZ)) (yoneda.map (f ≫ z2Z ≫ pZ)) hcomm) with haRdef
      have haRmap : yoneda.map aR =
          hpbRU.lift (yoneda.map (f ≫ z1Z ≫ pZ)) (yoneda.map (f ≫ z2Z ≫ pZ)) hcomm :=
        yoneda.map_preimage _
      have haRt : aR ≫ tU = f ≫ z1Z ≫ pZ := by
        apply yoneda.map_injective
        rw [CategoryTheory.Functor.map_comp, haRmap, hpbRU.lift_fst]
      have haRs : aR ≫ sU = f ≫ z2Z ≫ pZ := by
        apply yoneda.map_injective
        rw [CategoryTheory.Functor.map_comp, haRmap, hpbRU.lift_snd]
      refine ⟨Limits.pullback.lift f aR ?_, Limits.pullback.lift_fst _ _ _⟩
      apply Limits.pullback.hom_ext
      · calc f ≫ L ≫ Limits.pullback.fst gU gU = f ≫ z1Z ≫ pZ := by
              rw [hLfst]
          _ = aR ≫ tU := haRt.symm
          _ = aR ≫ j ≫ Limits.pullback.fst gU gU := by rw [hjfst]
      · calc f ≫ L ≫ Limits.pullback.snd gU gU = f ≫ z2Z ≫ pZ := by
              rw [hLsnd]
          _ = aR ≫ sU := haRs.symm
          _ = aR ≫ j ≫ Limits.pullback.snd gU gU := by rw [hjsnd]
  -- Scheme-side: lifting to `PV` iff an `X'`-point with matching chart coordinates exists.
  have hPVlift : ∀ (S : Scheme.{u}) (f : S ⟶ ZV),
      (∃ x : S ⟶ X',
        f ≫ z1Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource) =
            x ≫ yoneda.preimage (e0.hom ≫ R'0.toSource) ∧
          f ≫ z2Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource) = x ≫ t'X) ↔
        ∃ s : S ⟶ PV, s ≫ pV = f := by
    intro S f
    constructor
    · rintro ⟨x, hx1, hx2⟩
      have hcomm : f ≫ Limits.prod.lift (z1Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource))
            (z2Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource)) =
          x ≫ Limits.prod.lift (yoneda.preimage (e0.hom ≫ R'0.toSource)) t'X := by
        apply Limits.prod.hom_ext <;> simp [hx1, hx2]
      exact ⟨hPVpb.lift f x hcomm, hPVpb.lift_fst _ _ _⟩
    · rintro ⟨s, hs⟩
      have hz1 : s ≫ z1map = f ≫ z1Z := by
        calc s ≫ z1map = s ≫ pV ≫ z1Z := by rw [hpV1]
          _ = f ≫ z1Z := by rw [← Category.assoc, hs]
      have hz2 : s ≫ z2map = f ≫ z2Z := by
        calc s ≫ z2map = s ≫ pV ≫ z2Z := by rw [hpV2]
          _ = f ≫ z2Z := by rw [← Category.assoc, hs]
      refine ⟨s ≫ xmap, ?_, ?_⟩
      · calc f ≫ z1Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource)
            = s ≫ z1map ≫ yoneda.preimage (e1.hom ≫ R1.toSource) := by
              rw [← Category.assoc, ← Category.assoc, hz1]
          _ = s ≫ xmap ≫ yoneda.preimage (e0.hom ≫ R'0.toSource) := by
              exact congrArg (s ≫ ·) hζ1
      · calc f ≫ z2Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource)
            = s ≫ z2map ≫ yoneda.preimage (e1.hom ≫ R1.toSource) := by
              rw [← Category.assoc, ← Category.assoc, hz2]
          _ = s ≫ xmap ≫ t'X := by exact congrArg (s ≫ ·) hζ2
  obtain ⟨βraw1, βraw0, hSrcObj1, hBaseObj1, hSrcObj0, hBaseObj0, βraw1Comp, βraw1CompInv, βraw0Comp⟩ :=
    graphClosed_betaRaw W' V' v' π.U tUstack R1 R'0
  obtain ⟨β1, β2, κ0, eqζ1iso, eqζ2iso, isoA1, isoA2, hC1fst, hC1snd, hCXfst, hCXsnd, hsζ1, hsζ2, hTi, β1Comp, β1CompInv, β2Comp, κ0Comp, eqζ1Comp, eqζ2CompInv, isoA1Comp, isoA2CompInv⟩ :=
    graphClosed_factors W' W V' V v' v g R π' π tUstack htUstack Z pZ R1 e1 hpZeq X' R'0 e0 t'X ht'Xeq PV z1map z2map xmap hζ1 hζ2 βraw1 βraw0 hSrcObj1 hBaseObj1 hSrcObj0 hBaseObj0 βraw1Comp βraw1CompInv βraw0Comp
  have θExists : ∃ e : ofPresheafHom (yoneda.map (z1map ≫ pZ) ≫ π.a) ≫ π' ≅
        ofPresheafHom (yoneda.map (z2map ≫ pZ) ≫ π.a) ≫ π',
      ∀ (S : Scheme.{u}) (s : S ⟶ PV),
        ((e.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
          eqToHom (hTi S (s ≫ z1map ≫ pZ)).symm ≫
            (eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj
              (hC1snd S (s ≫ z1map)).symm) ≫
            (R1.objOf (e1.hom.app (Opposite.op S) (s ≫ z1map))).iso.inv ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (hC1fst S (s ≫ z1map)))) ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ1 S s))) ≫
            (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (hCXfst S (s ≫ xmap)).symm) ≫
            (R'0.objOf (e0.hom.app (Opposite.op S) (s ≫ xmap))).iso.hom ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (hCXsnd S (s ≫ xmap)))) ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ2 S s)).symm) ≫
            (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (hC1fst S (s ≫ z2map)).symm) ≫
            (R1.objOf (e1.hom.app (Opposite.op S) (s ≫ z2map))).iso.hom ≫
            eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj
              (hC1snd S (s ≫ z2map)))) ≫
            eqToHom (hTi S (s ≫ z2map ≫ pZ)) := by
    refine ⟨isoA1 ≪≫ β1.symm ≪≫ eqζ1iso ≪≫ κ0 ≪≫ eqζ2iso.symm ≪≫ β2 ≪≫ isoA2.symm, ?_⟩
    intro S s
    have hsplit : (((isoA1 ≪≫ β1.symm ≪≫ eqζ1iso ≪≫ κ0 ≪≫ eqζ2iso.symm ≪≫ β2 ≪≫ isoA2.symm).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) =
        ((((isoA1)).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
        ((((β1.symm)).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
        ((((eqζ1iso)).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
        ((((κ0)).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
        ((((eqζ2iso.symm)).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
        ((((β2)).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) ≫
        ((((isoA2.symm)).hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) := rfl
    refine hsplit.trans ?_
    simp only [Iso.symm_hom, isoA1Comp, β1CompInv, eqζ1Comp, κ0Comp, eqζ2CompInv, β2Comp, isoA2CompInv]; try exact rfl
  choose θ θComp using θExists
  set tt := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} π' π'
    (ofPresheafHom (yoneda.map (z1map ≫ pZ) ≫ π.a))
    (ofPresheafHom (yoneda.map (z2map ≫ pZ) ≫ π.a)) θ with htt
  obtain ⟨U0, φ, hφfin, g₁, g₂, hg₁, hg₂, hclass, -⟩ :=
    finite_sections_classify_lifts π' hπ'fin PV tt
  refine ⟨U0, φ, hφfin, g₁, g₂, hg₁, hg₂, ?_⟩
  intro S f
  have htfst : ∀ s : S ⟶ PV,
      ((tt.app ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk s))).fst =
        ULift.up (Discrete.mk (π.a.app (Opposite.op S) (s ≫ z1map ≫ pZ))) := fun s => rfl
  have htsnd : ∀ s : S ⟶ PV,
      ((tt.app ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk s))).snd =
        ULift.up (Discrete.mk (π.a.app (Opposite.op S) (s ≫ z2map ≫ pZ))) := fun s => rfl
  have htiso : ∀ s : S ⟶ PV,
      ((tt.app ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk s))).iso.hom =
        ((θ.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk s))) := fun s => rfl
  constructor
  · intro hfactor
    have heqπ : π.a.app (Opposite.op S) (f ≫ z1Z ≫ pZ) =
        π.a.app (Opposite.op S) (f ≫ z2Z ≫ pZ) := (hReq S f).mp hfactor
    let b1 : (v'.app ⟨Opposite.op S⟩).toFunctor.obj
        (ULift.up (Discrete.mk (f ≫ z1Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource)))) ≅
      (π'.app ⟨Opposite.op S⟩).toFunctor.obj
        (ULift.up (Discrete.mk (π.a.app (Opposite.op S) (f ≫ z1Z ≫ pZ)))) :=
      eqToIso (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hC1fst S (f ≫ z1Z)).symm) ≪≫
        (R1.objOf (e1.hom.app (Opposite.op S) (f ≫ z1Z))).iso ≪≫
        eqToIso (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hC1snd S (f ≫ z1Z))) ≪≫
        eqToIso (hTi S (f ≫ z1Z ≫ pZ))
    let b2 : (v'.app ⟨Opposite.op S⟩).toFunctor.obj
        (ULift.up (Discrete.mk (f ≫ z2Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource)))) ≅
      (π'.app ⟨Opposite.op S⟩).toFunctor.obj
        (ULift.up (Discrete.mk (π.a.app (Opposite.op S) (f ≫ z2Z ≫ pZ)))) :=
      eqToIso (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hC1fst S (f ≫ z2Z)).symm) ≪≫
        (R1.objOf (e1.hom.app (Opposite.op S) (f ≫ z2Z))).iso ≪≫
        eqToIso (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hC1snd S (f ≫ z2Z))) ≪≫
        eqToIso (hTi S (f ≫ z2Z ≫ pZ))
    let αeq : ULift.up (Discrete.mk (π.a.app (Opposite.op S) (f ≫ z1Z ≫ pZ))) ≅
        ULift.up (Discrete.mk (π.a.app (Opposite.op S) (f ≫ z2Z ≫ pZ))) :=
      eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) heqπ)
    let ciso : (v'.app ⟨Opposite.op S⟩).toFunctor.obj
        (ULift.up (Discrete.mk (f ≫ z1Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource)))) ≅
      (v'.app ⟨Opposite.op S⟩).toFunctor.obj
        (ULift.up (Discrete.mk (f ≫ z2Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource)))) :=
      b1 ≪≫ (π'.app ⟨Opposite.op S⟩).toFunctor.mapIso αeq ≪≫ b2.symm
    let c : CategoricalPullback (v'.app ⟨Opposite.op S⟩).toFunctor
        (v'.app ⟨Opposite.op S⟩).toFunctor :=
      ⟨ULift.up (Discrete.mk (f ≫ z1Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource))),
       ULift.up (Discrete.mk (f ≫ z2Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource))), ciso⟩
    haveI := R'0.isEquivalence (Opposite.op S)
    let pre := (R'0.equiv (Opposite.op S)).objPreimage c
    let q0 := pre.down.as
    have eobj : R'0.objOf q0 ≅ c := (R'0.equiv (Opposite.op S)).objObjPreimageIso c
    have hDiscEq : ∀ {a b : (schemeStack V').toSchPseudofunctor.obj ⟨Opposite.op S⟩}
        (k : a ⟶ b), a = b := by
      intro a b k
      apply ULift.ext
      apply Discrete.ext
      exact CategoryTheory.Discrete.eq_of_hom k
    let x : S ⟶ X' := e0.inv.app (Opposite.op S) q0
    have hq0x : e0.hom.app (Opposite.op S) x = q0 := by simp [x]
    have hfstTriple : (R'0.objOf q0).fst =
        ULift.up (Discrete.mk (f ≫ z1Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) :=
      hDiscEq eobj.hom.fst
    have hsndTriple : (R'0.objOf q0).snd =
        ULift.up (Discrete.mk (f ≫ z2Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) :=
      hDiscEq eobj.hom.snd
    have hx1 : x ≫ yoneda.preimage (e0.hom ≫ R'0.toSource) =
        f ≫ z1Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource) := by
      have h1 : (R'0.objOf (e0.hom.app (Opposite.op S) x)).fst =
          ULift.up (Discrete.mk (x ≫ yoneda.preimage (e0.hom ≫ R'0.toSource))) := hCXfst S x
      rw [hq0x] at h1
      have h2 : ULift.up (Discrete.mk (x ≫ yoneda.preimage (e0.hom ≫ R'0.toSource))) =
          ULift.up (Discrete.mk (f ≫ z1Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) :=
        h1.symm.trans hfstTriple
      exact congrArg (fun d => d.as) (congrArg ULift.down h2)
    have hx2 : x ≫ t'X =
        f ≫ z2Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource) := by
      have h1 : (R'0.objOf (e0.hom.app (Opposite.op S) x)).snd =
          ULift.up (Discrete.mk (x ≫ t'X)) := hCXsnd S x
      rw [hq0x] at h1
      have h2 : ULift.up (Discrete.mk (x ≫ t'X)) =
          ULift.up (Discrete.mk (f ≫ z2Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource))) :=
        h1.symm.trans hsndTriple
      exact congrArg (fun d => d.as) (congrArg ULift.down h2)
    have hcomm : f ≫ Limits.prod.lift (z1Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource))
          (z2Z ≫ yoneda.preimage (e1.hom ≫ R1.toSource)) =
        x ≫ Limits.prod.lift (yoneda.preimage (e0.hom ≫ R'0.toSource)) t'X := by
      apply Limits.prod.hom_ext <;> simp [Category.assoc, ← hx1, ← hx2]
    let sPV : S ⟶ PV := hPVpb.lift f x hcomm
    have hsPVpV : sPV ≫ pV = f := hPVpb.lift_fst f x hcomm
    have hsPVx : sPV ≫ xmap = x := hPVpb.lift_snd f x hcomm
    have hs1 : sPV ≫ z1map = f ≫ z1Z := by
      calc sPV ≫ z1map = sPV ≫ pV ≫ z1Z := by rw [hpV1]
        _ = f ≫ z1Z := by rw [← Category.assoc, hsPVpV]
    have hs2 : sPV ≫ z2map = f ≫ z2Z := by
      calc sPV ≫ z2map = sPV ≫ pV ≫ z2Z := by rw [hpV2]
        _ = f ≫ z2Z := by rw [← Category.assoc, hsPVpV]
    refine ⟨sPV, hsPVpV, ?_⟩
    -- Small transport lemmas for the final section equality.
    have mapEqToHom : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
        {X Y : C} (h : X = Y), F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
      intro C D _ _ F X Y h
      subst h
      simp
    have heqToHomSelf : ∀ {C : Type (u + 1)} [Category.{u} C] {X : C} (h : X = X),
        eqToHom h = 𝟙 X := by
      intro C _ X h
      exact eqToHom_refl X h
    have hmapDisc : ∀ {a b : (schemeStack V').toSchPseudofunctor.obj ⟨Opposite.op S⟩}
        (k : a ⟶ b), (v'.app ⟨Opposite.op S⟩).toFunctor.map k =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hDiscEq k)) := by
      intro a b k
      have hk : k = eqToHom (hDiscEq k) := by
        let a' : ULift.{u + 1} (Discrete (S ⟶ V')) := a
        let b' : ULift.{u + 1} (Discrete (S ⟶ V')) := b
        exact Subsingleton.elim (α := a'.down ⟶ b'.down) _ _
      rw [hk]
      exact mapEqToHom _ _
    let bOf : ∀ w : S ⟶ Z,
        (v'.app ⟨Opposite.op S⟩).toFunctor.obj
          (ULift.up (Discrete.mk (w ≫ yoneda.preimage (e1.hom ≫ R1.toSource)))) ≅
        (π'.app ⟨Opposite.op S⟩).toFunctor.obj
          (ULift.up (Discrete.mk (π.a.app (Opposite.op S) (w ≫ pZ)))) :=
      fun w => eqToIso (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hC1fst S w).symm) ≪≫
        (R1.objOf (e1.hom.app (Opposite.op S) w)).iso ≪≫
        eqToIso (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hC1snd S w)) ≪≫
        eqToIso (hTi S (w ≫ pZ))
    have hBinvGen : ∀ (w z : S ⟶ Z) (h : w = z)
        {Y : W'.toSchPseudofunctor.obj ⟨Opposite.op S⟩}
        (k : (v'.app ⟨Opposite.op S⟩).toFunctor.obj
          (ULift.up (Discrete.mk (z ≫ yoneda.preimage (e1.hom ≫ R1.toSource)))) ⟶ Y),
        (bOf w).inv ≫
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m))
              (congrArg (· ≫ yoneda.preimage (e1.hom ≫ R1.toSource)) h))) ≫ k =
        eqToHom (congrArg (π'.app ⟨Opposite.op S⟩).toFunctor.obj
          (congrArg (fun m => ULift.up (Discrete.mk m))
            (congrArg (π.a.app (Opposite.op S)) (congrArg (· ≫ pZ) h)))) ≫
          (bOf z).inv ≫ k := by
      intro w z h Y k
      subst h
      simp [heqToHomSelf]
    have hBhomGen : ∀ (w z : S ⟶ Z) (h : w = z)
        {X : W'.toSchPseudofunctor.obj ⟨Opposite.op S⟩}
        (k : X ⟶ (v'.app ⟨Opposite.op S⟩).toFunctor.obj
          (ULift.up (Discrete.mk (z ≫ yoneda.preimage (e1.hom ≫ R1.toSource))))),
        k ≫ eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m))
              (congrArg (· ≫ yoneda.preimage (e1.hom ≫ R1.toSource)) h)).symm) ≫
          (bOf w).hom =
        k ≫ (bOf z).hom ≫
          eqToHom (congrArg (π'.app ⟨Opposite.op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m))
              (congrArg (π.a.app (Opposite.op S)) (congrArg (· ≫ pZ) h)).symm)) := by
      intro w z h X k
      subst h
      simp [heqToHomSelf]
    have hmidGen : ∀ {Y : W'.toSchPseudofunctor.obj ⟨Opposite.op S⟩}
        (k : (π'.app ⟨Opposite.op S⟩).toFunctor.obj
          (ULift.up (Discrete.mk (π.a.app (Opposite.op S) (f ≫ z2Z ≫ pZ)))) ⟶ Y),
        (bOf (f ≫ z1Z)).inv ≫ ciso.hom ≫ (bOf (f ≫ z2Z)).hom ≫ k =
          ((π'.app ⟨Opposite.op S⟩).toFunctor.mapIso αeq).hom ≫ k := by
      intro Y k
      show b1.inv ≫ (b1.hom ≫ ((π'.app ⟨Opposite.op S⟩).toFunctor.mapIso αeq).hom ≫
        b2.inv) ≫ b2.hom ≫ k = _
      simp [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
    have hMiddle : ∀ (u : S ⟶ PV) (x' : S ⟶ X') (z1' z2' : S ⟶ Z)
        (ciso' : (v'.app ⟨Opposite.op S⟩).toFunctor.obj
            (ULift.up (Discrete.mk (z1' ≫ yoneda.preimage (e1.hom ≫ R1.toSource)))) ≅
          (v'.app ⟨Opposite.op S⟩).toFunctor.obj
            (ULift.up (Discrete.mk (z2' ≫ yoneda.preimage (e1.hom ≫ R1.toSource)))))
        (e : R'0.objOf (e0.hom.app (Opposite.op S) x') ≅
          ⟨ULift.up (Discrete.mk (z1' ≫ yoneda.preimage (e1.hom ≫ R1.toSource))),
           ULift.up (Discrete.mk (z2' ≫ yoneda.preimage (e1.hom ≫ R1.toSource))), ciso'⟩)
        (hu1 : u ≫ z1map = z1') (hu2 : u ≫ z2map = z2') (hux : u ≫ xmap = x'),
        eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ1 S u))) ≫
          (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXfst S (u ≫ xmap)).symm) ≫
            (R'0.objOf (e0.hom.app (Opposite.op S) (u ≫ xmap))).iso.hom ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXsnd S (u ≫ xmap)))) ≫
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ2 S u)).symm) =
        eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m))
              (congrArg (· ≫ yoneda.preimage (e1.hom ≫ R1.toSource)) hu1))) ≫ ciso'.hom ≫
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m))
              (congrArg (· ≫ yoneda.preimage (e1.hom ≫ R1.toSource)) hu2)).symm) := by
      intro u x' z1' z2' ciso' e hu1 hu2 hux
      subst hu1
      subst hu2
      subst hux
      have hew : eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hDiscEq e.hom.fst)) ≫
            ciso'.hom =
          (R'0.objOf (e0.hom.app (Opposite.op S) (u ≫ xmap))).iso.hom ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hDiscEq e.hom.snd)) := by
        have h := e.hom.w
        rw [hmapDisc e.hom.fst, hmapDisc e.hom.snd] at h
        exact h
      have hfirst : (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ1 S u))) ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXfst S (u ≫ xmap)).symm)) ≫
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hDiscEq e.hom.fst)) = 𝟙 _ := by
        refine Eq.trans (Category.assoc _ _ _) ?_
        refine Eq.trans (congrArg _ (eqToHom_trans _ _)) ?_
        refine Eq.trans (eqToHom_trans _ _) ?_
        exact heqToHomSelf _
      have hlast : (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (hDiscEq e.hom.snd).symm) ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXsnd S (u ≫ xmap)))) ≫
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ2 S u)).symm) = 𝟙 _ := by
        refine Eq.trans (Category.assoc _ _ _) ?_
        refine Eq.trans (congrArg _ (eqToHom_trans _ _)) ?_
        refine Eq.trans (eqToHom_trans _ _) ?_
        exact heqToHomSelf _
      have hobjIso : (R'0.objOf (e0.hom.app (Opposite.op S) (u ≫ xmap))).iso.hom =
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hDiscEq e.hom.fst)) ≫
            ciso'.hom ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hDiscEq e.hom.snd).symm) := by
        calc (R'0.objOf (e0.hom.app (Opposite.op S) (u ≫ xmap))).iso.hom
            = ((R'0.objOf (e0.hom.app (Opposite.op S) (u ≫ xmap))).iso.hom ≫
                eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hDiscEq e.hom.snd))) ≫
                eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hDiscEq e.hom.snd).symm) := by
              rw [Category.assoc, eqToHom_trans, heqToHomSelf, Category.comp_id]
          _ = eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hDiscEq e.hom.fst)) ≫
                ciso'.hom ≫
                eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hDiscEq e.hom.snd).symm) := by
              rw [← hew, Category.assoc]
      have hfirstGen : ∀ {Y : W'.toSchPseudofunctor.obj ⟨Opposite.op S⟩}
          (k : (v'.app ⟨Opposite.op S⟩).toFunctor.obj
            (ULift.up (Discrete.mk ((u ≫ z1map) ≫ yoneda.preimage (e1.hom ≫ R1.toSource)))) ⟶ Y),
          eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ1 S u))) ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXfst S (u ≫ xmap)).symm) ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hDiscEq e.hom.fst)) ≫ k = k := by
        intro Y k
        rw [← Category.assoc
            (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ1 S u))))
            (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXfst S (u ≫ xmap)).symm))
            (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hDiscEq e.hom.fst)) ≫ k),
          ← Category.assoc
            (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
                (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ1 S u))) ≫
              eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXfst S (u ≫ xmap)).symm))
            (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hDiscEq e.hom.fst))) k,
          hfirst]
        exact Category.id_comp _
      have hlastGen : ∀ {X : W'.toSchPseudofunctor.obj ⟨Opposite.op S⟩}
          (k : X ⟶ (v'.app ⟨Opposite.op S⟩).toFunctor.obj
            (ULift.up (Discrete.mk ((u ≫ z2map) ≫ yoneda.preimage (e1.hom ≫ R1.toSource))))),
          k ≫ eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hDiscEq e.hom.snd).symm) ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXsnd S (u ≫ xmap))) ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ2 S u)).symm) = k := by
        intro X k
        rw [← Category.assoc k
            (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hDiscEq e.hom.snd).symm))
            (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXsnd S (u ≫ xmap))) ≫
              eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
                (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ2 S u)).symm)),
          ← Category.assoc
            (k ≫ eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hDiscEq e.hom.snd).symm))
            (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXsnd S (u ≫ xmap))))
            (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ2 S u)).symm)),
          Category.assoc k
            (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hDiscEq e.hom.snd).symm))
            (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXsnd S (u ≫ xmap)))),
          Category.assoc k
            (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hDiscEq e.hom.snd).symm) ≫
              eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXsnd S (u ≫ xmap))))
            (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ2 S u)).symm)),
          hlast]
        exact Category.comp_id _
      rw [hobjIso]
      simp only [heqToHomSelf, Category.id_comp, Category.comp_id]
      simp only [Category.assoc, hfirstGen, hlastGen]
      exact hfirstGen ciso'.hom
    have e' : R'0.objOf (e0.hom.app (Opposite.op S) x) ≅ c :=
      eqToIso (congrArg R'0.objOf hq0x) ≪≫ eobj
    have hMiddleApp := hMiddle sPV x (f ≫ z1Z) (f ≫ z2Z) ciso e' hs1 hs2 hsPVx
    have hθdecomp : ((θ.hom.as.app ⟨Opposite.op S⟩).toNatTrans.app (ULift.up (Discrete.mk sPV))) =
        (bOf (sPV ≫ z1map)).inv ≫
          (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ1 S sPV))) ≫
            (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXfst S (sPV ≫ xmap)).symm) ≫
              (R'0.objOf (e0.hom.app (Opposite.op S) (sPV ≫ xmap))).iso.hom ≫
              eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXsnd S (sPV ≫ xmap)))) ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ2 S sPV)).symm)) ≫
          (bOf (sPV ≫ z2map)).hom := by
      rw [θComp S sPV]
      show eqToHom (hTi S (sPV ≫ z1map ≫ pZ)).symm ≫
            (eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj
              (hC1snd S (sPV ≫ z1map)).symm) ≫
            (R1.objOf (e1.hom.app (Opposite.op S) (sPV ≫ z1map))).iso.inv ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (hC1fst S (sPV ≫ z1map)))) ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ1 S sPV))) ≫
            (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (hCXfst S (sPV ≫ xmap)).symm) ≫
              (R'0.objOf (e0.hom.app (Opposite.op S) (sPV ≫ xmap))).iso.hom ≫
              eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
                (hCXsnd S (sPV ≫ xmap)))) ≫
            eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ2 S sPV)).symm) ≫
            (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
              (hC1fst S (sPV ≫ z2map)).symm) ≫
              (R1.objOf (e1.hom.app (Opposite.op S) (sPV ≫ z2map))).iso.hom ≫
              eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj
                (hC1snd S (sPV ≫ z2map)))) ≫
            eqToHom (hTi S (sPV ≫ z2map ≫ pZ)) =
          (eqToIso (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hC1fst S (sPV ≫ z1map)).symm) ≪≫
            (R1.objOf (e1.hom.app (Opposite.op S) (sPV ≫ z1map))).iso ≪≫
            eqToIso (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hC1snd S (sPV ≫ z1map))) ≪≫
            eqToIso (hTi S ((sPV ≫ z1map) ≫ pZ))).inv ≫
            (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
                (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ1 S sPV))) ≫
              (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXfst S (sPV ≫ xmap)).symm) ≫
                (R'0.objOf (e0.hom.app (Opposite.op S) (sPV ≫ xmap))).iso.hom ≫
                eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXsnd S (sPV ≫ xmap)))) ≫
              eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
                (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ2 S sPV)).symm)) ≫
            (eqToIso (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hC1fst S (sPV ≫ z2map)).symm) ≪≫
              (R1.objOf (e1.hom.app (Opposite.op S) (sPV ≫ z2map))).iso ≪≫
              eqToIso (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hC1snd S (sPV ≫ z2map))) ≪≫
              eqToIso (hTi S ((sPV ≫ z2map) ≫ pZ))).hom
      simp only [Category.assoc, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        eqToIso.hom, eqToIso.inv]
      refine Eq.trans ?_ (congrArg (fun t => eqToHom (hTi S (sPV ≫ z1map ≫ pZ)).symm ≫ eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hC1snd S (sPV ≫ z1map)).symm) ≫ (R1.objOf (e1.hom.app (Opposite.op S) (sPV ≫ z1map))).iso.inv ≫ eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hC1fst S (sPV ≫ z1map))) ≫ t) (Category.assoc (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ1 S sPV)))) (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXfst S (sPV ≫ xmap)).symm) ≫ (R'0.objOf (e0.hom.app (Opposite.op S) (sPV ≫ xmap))).iso.hom ≫ eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXsnd S (sPV ≫ xmap))) ≫ eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ2 S sPV)).symm)) (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hC1fst S (sPV ≫ z2map)).symm) ≫ (R1.objOf (e1.hom.app (Opposite.op S) (sPV ≫ z2map))).iso.hom ≫ eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hC1snd S (sPV ≫ z2map))) ≫ eqToHom (hTi S (sPV ≫ z2map ≫ pZ)))).symm)
      refine Eq.trans ?_ (congrArg (fun t => eqToHom (hTi S (sPV ≫ z1map ≫ pZ)).symm ≫ eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hC1snd S (sPV ≫ z1map)).symm) ≫ (R1.objOf (e1.hom.app (Opposite.op S) (sPV ≫ z1map))).iso.inv ≫ eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hC1fst S (sPV ≫ z1map))) ≫ eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ1 S sPV))) ≫ t) (Category.assoc (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXfst S (sPV ≫ xmap)).symm)) ((R'0.objOf (e0.hom.app (Opposite.op S) (sPV ≫ xmap))).iso.hom ≫ eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXsnd S (sPV ≫ xmap))) ≫ eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ2 S sPV)).symm)) (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hC1fst S (sPV ≫ z2map)).symm) ≫ (R1.objOf (e1.hom.app (Opposite.op S) (sPV ≫ z2map))).iso.hom ≫ eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hC1snd S (sPV ≫ z2map))) ≫ eqToHom (hTi S (sPV ≫ z2map ≫ pZ)))).symm)
      refine Eq.trans ?_ (congrArg (fun t => eqToHom (hTi S (sPV ≫ z1map ≫ pZ)).symm ≫ eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hC1snd S (sPV ≫ z1map)).symm) ≫ (R1.objOf (e1.hom.app (Opposite.op S) (sPV ≫ z1map))).iso.inv ≫ eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hC1fst S (sPV ≫ z1map))) ≫ eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ1 S sPV))) ≫ eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXfst S (sPV ≫ xmap)).symm) ≫ t) (Category.assoc ((R'0.objOf (e0.hom.app (Opposite.op S) (sPV ≫ xmap))).iso.hom) (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXsnd S (sPV ≫ xmap))) ≫ eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ2 S sPV)).symm)) (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hC1fst S (sPV ≫ z2map)).symm) ≫ (R1.objOf (e1.hom.app (Opposite.op S) (sPV ≫ z2map))).iso.hom ≫ eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hC1snd S (sPV ≫ z2map))) ≫ eqToHom (hTi S (sPV ≫ z2map ≫ pZ)))).symm)
      refine Eq.trans ?_ (congrArg (fun t => eqToHom (hTi S (sPV ≫ z1map ≫ pZ)).symm ≫ eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hC1snd S (sPV ≫ z1map)).symm) ≫ (R1.objOf (e1.hom.app (Opposite.op S) (sPV ≫ z1map))).iso.inv ≫ eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hC1fst S (sPV ≫ z1map))) ≫ eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ1 S sPV))) ≫ eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXfst S (sPV ≫ xmap)).symm) ≫ (R'0.objOf (e0.hom.app (Opposite.op S) (sPV ≫ xmap))).iso.hom ≫ t) (Category.assoc (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hCXsnd S (sPV ≫ xmap)))) (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (congrArg (fun m => ULift.up (Discrete.mk m)) (hsζ2 S sPV)).symm)) (eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj (hC1fst S (sPV ≫ z2map)).symm) ≫ (R1.objOf (e1.hom.app (Opposite.op S) (sPV ≫ z2map))).iso.hom ≫ eqToHom (congrArg (tUstack.app ⟨Opposite.op S⟩).toFunctor.obj (hC1snd S (sPV ≫ z2map))) ≫ eqToHom (hTi S (sPV ≫ z2map ≫ pZ)))).symm)
      exact rfl
    have hcl := hclass (Opposite.op S) (ULift.up (Discrete.mk sPV))
    apply hcl.mp
    have ep1 : sPV ≫ z1map ≫ pZ = f ≫ z1Z ≫ pZ := by
      calc sPV ≫ z1map ≫ pZ = (sPV ≫ z1map) ≫ pZ := (Category.assoc _ _ _).symm
        _ = (f ≫ z1Z) ≫ pZ := congrArg (· ≫ pZ) hs1
        _ = f ≫ z1Z ≫ pZ := Category.assoc _ _ _
    have ep2 : sPV ≫ z2map ≫ pZ = f ≫ z2Z ≫ pZ := by
      calc sPV ≫ z2map ≫ pZ = (sPV ≫ z2map) ≫ pZ := (Category.assoc _ _ _).symm
        _ = (f ≫ z2Z) ≫ pZ := congrArg (· ≫ pZ) hs2
        _ = f ≫ z2Z ≫ pZ := Category.assoc _ _ _
    have heps : π.a.app (Opposite.op S) (sPV ≫ z1map ≫ pZ) =
        π.a.app (Opposite.op S) (sPV ≫ z2map ≫ pZ) := by
      rw [ep1, ep2]
      exact heqπ
    refine ⟨eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) heps), ?_⟩
    rw [htiso sPV, θComp S sPV]
    have hαmap : ((π'.app ⟨Opposite.op S⟩).toFunctor.mapIso αeq).hom =
        eqToHom (congrArg (π'.app ⟨Opposite.op S⟩).toFunctor.obj
          (congrArg (fun m => ULift.up (Discrete.mk m)) heqπ)) := by
      show (π'.app ⟨Opposite.op S⟩).toFunctor.map
          (eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) heqπ)) = _
      exact mapEqToHom _ _
    have hfin : (π'.app ⟨Opposite.op S⟩).toFunctor.map
          (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) heps)).hom =
        eqToHom (congrArg (π'.app ⟨Opposite.op S⟩).toFunctor.obj
          (congrArg (fun m => ULift.up (Discrete.mk m)) heps)) := by
      show (π'.app ⟨Opposite.op S⟩).toFunctor.map
          (eqToHom (congrArg (fun m => ULift.up (Discrete.mk m)) heps)) = _
      exact mapEqToHom _ _
    have hstep : eqToHom (congrArg (π'.app ⟨Opposite.op S⟩).toFunctor.obj
          (congrArg (fun m => ULift.up (Discrete.mk m)) heps)) =
        eqToHom (congrArg (π'.app ⟨Opposite.op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m))
              (congrArg (π.a.app (Opposite.op S)) (congrArg (· ≫ pZ) hs1)))) ≫
          eqToHom (congrArg (π'.app ⟨Opposite.op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m)) heqπ)) ≫
          eqToHom (congrArg (π'.app ⟨Opposite.op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m))
              (congrArg (π.a.app (Opposite.op S)) (congrArg (· ≫ pZ) hs2)).symm)) := by
      rw [eqToHom_trans, eqToHom_trans]
      exact congrArg eqToHom (proof_irrel _ _)
    refine Eq.trans hfin ?_
    refine Eq.trans hstep ?_
    refine Eq.trans (congrArg (fun t => eqToHom (congrArg (π'.app ⟨Opposite.op S⟩).toFunctor.obj
              (congrArg (fun m => ULift.up (Discrete.mk m))
                (congrArg (π.a.app (Opposite.op S)) (congrArg (· ≫ pZ) hs1)))) ≫ t ≫ eqToHom (congrArg (π'.app ⟨Opposite.op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m))
              (congrArg (π.a.app (Opposite.op S)) (congrArg (· ≫ pZ) hs2)).symm))) hαmap.symm) ?_
    refine Eq.trans (congrArg (fun t => eqToHom (congrArg (π'.app ⟨Opposite.op S⟩).toFunctor.obj
              (congrArg (fun m => ULift.up (Discrete.mk m))
                (congrArg (π.a.app (Opposite.op S)) (congrArg (· ≫ pZ) hs1)))) ≫ t) (hmidGen (eqToHom (congrArg (π'.app ⟨Opposite.op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m))
              (congrArg (π.a.app (Opposite.op S)) (congrArg (· ≫ pZ) hs2)).symm)))).symm) ?_
    refine Eq.trans (congrArg (fun t => eqToHom (congrArg (π'.app ⟨Opposite.op S⟩).toFunctor.obj
              (congrArg (fun m => ULift.up (Discrete.mk m))
                (congrArg (π.a.app (Opposite.op S)) (congrArg (· ≫ pZ) hs1)))) ≫ (bOf (f ≫ z1Z)).inv ≫ t)
      (hBhomGen (sPV ≫ z2map) (f ≫ z2Z) hs2 ciso.hom).symm) ?_
    refine Eq.trans (hBinvGen (sPV ≫ z1map) (f ≫ z1Z) hs1
      (ciso.hom ≫
        eqToHom (congrArg (v'.app ⟨Opposite.op S⟩).toFunctor.obj
          (congrArg (fun m => ULift.up (Discrete.mk m))
            (congrArg (· ≫ yoneda.preimage (e1.hom ≫ R1.toSource)) hs2)).symm) ≫
        (bOf (sPV ≫ z2map)).hom)).symm ?_
    rw [← θComp S sPV, hθdecomp]
    refine Eq.trans ?_ (congrArg (fun t => (bOf (sPV ≫ z1map)).inv ≫ t ≫
      (bOf (sPV ≫ z2map)).hom) hMiddleApp).symm
    simp only [Category.assoc]
    exact rfl
  · rintro ⟨s, hsPV, hseq⟩
    have hcl := hclass (Opposite.op S) (ULift.up (Discrete.mk s))
    obtain ⟨α, -⟩ := hcl.mpr hseq
    have hαeq : ((tt.app ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk s))).fst =
        ((tt.app ⟨Opposite.op S⟩).toFunctor.obj (ULift.up (Discrete.mk s))).snd :=
      CategoryTheory.IsDiscrete.eq_of_hom α.hom
    rw [htfst s, htsnd s] at hαeq
    have hπ : π.a.app (Opposite.op S) (s ≫ z1map ≫ pZ) =
        π.a.app (Opposite.op S) (s ≫ z2map ≫ pZ) :=
      congrArg (fun d => d.as) (congrArg ULift.down hαeq)
    have hz1 : s ≫ z1map = f ≫ z1Z := by
      calc s ≫ z1map = s ≫ pV ≫ z1Z := by rw [hpV1]
        _ = f ≫ z1Z := by rw [← Category.assoc, hsPV]
    have hz2 : s ≫ z2map = f ≫ z2Z := by
      calc s ≫ z2map = s ≫ pV ≫ z2Z := by rw [hpV2]
        _ = f ≫ z2Z := by rw [← Category.assoc, hsPV]
    have e1 : s ≫ z1map ≫ pZ = f ≫ z1Z ≫ pZ := by
      calc s ≫ z1map ≫ pZ = (s ≫ z1map) ≫ pZ := (Category.assoc _ _ _).symm
        _ = (f ≫ z1Z) ≫ pZ := congrArg (· ≫ pZ) hz1
        _ = f ≫ z1Z ≫ pZ := Category.assoc _ _ _
    have e2 : s ≫ z2map ≫ pZ = f ≫ z2Z ≫ pZ := by
      calc s ≫ z2map ≫ pZ = (s ≫ z2map) ≫ pZ := (Category.assoc _ _ _).symm
        _ = (f ≫ z2Z) ≫ pZ := congrArg (· ≫ pZ) hz2
        _ = f ≫ z2Z ≫ pZ := Category.assoc _ _ _
    apply (hReq S f).mpr
    rw [← e1, ← e2]
    exact hπ

end HodgeAtoms.Stack
