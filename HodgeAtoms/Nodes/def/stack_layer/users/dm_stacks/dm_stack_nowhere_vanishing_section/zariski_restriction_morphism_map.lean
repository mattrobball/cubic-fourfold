module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_object_map
public import HodgeAtoms.Nodes.«def».dm_stack_nowhere_vanishing_section.zariski_restriction_open_triangle_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The modification axiom of the site arrow induced by an inclusion of opens `W ⊆ V` of `U`. -/
@[blueprint "def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_map_naturality"]
theorem zariskiRestrictionMap_naturality (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (C : U.Opens ⥤ Scheme.{u}) (incl : ∀ W, C.obj W ⟶ U)
    (hinc : ∀ {W V} (i : W ⟶ V), C.map i ≫ incl V = incl W)
    {W V : U.Opens} (i : W ⟶ V) {B B' : Scheme.{u}ᵒᵖ}
    (k : B ⟶ B') (x : B.unop ⟶ C.obj W) :
    (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (incl W))).vcomp
        u).naturality k.toLoc).hom.toNatTrans.app
        (ULift.up.{u + 1} (Discrete.mk x)) ≫ (Y.map k.toLoc).toFunctor.map
          (((u.app ⟨B⟩).toFunctor.mapIso
            (eqToIso (congrArg (fun x => ULift.up.{u + 1} (Discrete.mk x))
              (HodgeAtoms.DMStackDerived.zariskiOpenTriangle_eq U C incl hinc i B.unop x)))).hom) =
      ((u.app ⟨B'⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun x => ULift.up.{u + 1} (Discrete.mk x))
          (HodgeAtoms.DMStackDerived.zariskiOpenTriangle_eq U C incl hinc i B'.unop
            (k.unop ≫ x))))).hom ≫
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (incl V))).vcomp
            u).app ⟨B'⟩).toFunctor.map
          (⟨by simp only [Category.assoc]⟩ :
            (ULift.up.{u + 1} (Discrete.mk ((k.unop ≫ x) ≫ C.map i))) ⟶
              (ULift.up.{u + 1} (Discrete.mk (k.unop ≫ (x ≫ C.map i))))) ≫
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (incl V))).vcomp
            u).naturality k.toLoc).hom.toNatTrans.app
          (ULift.up.{u + 1} (Discrete.mk (x ≫ C.map i))) :=
  schemeTriangle_naturality Y U (C.obj W) (C.obj V) u
    (incl W) (incl V) (C.map i) (hinc i)
    (fun B x => (u.app ⟨B⟩).toFunctor.mapIso
      (eqToIso (congrArg (fun x => ULift.up.{u + 1} (Discrete.mk x))
        (show x ≫ incl W = (x ≫ C.map i) ≫ incl V by
          rw [Category.assoc, hinc i]))))
    (fun _ _ => rfl) k x


/-- The arrow of `Y_et` attached to an inclusion of opens `W ⊆ V` of `U`: the inclusion of open
subschemes, with the canonical modification. -/
@[blueprint "def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_morphism_map"]
def zariskiRestrictionMap (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u) :
    ∀ {W V : U.Opens}, (W ⟶ V) →
      (zariskiRestrictionObj Y U u hu W ⟶ zariskiRestrictionObj Y U u hu V) :=
  fun {_W _V} i =>
    EtaleSiteHom.ofComponents
      (AlgSpace.ofScheme.map ((U.restrictFunctor ⋙ Over.forget U).map i))
      (fun B x => (u.app ⟨B⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun x => ULift.up.{u + 1} (Discrete.mk x))
          (HodgeAtoms.DMStackDerived.zariskiOpenTriangle_eq U (U.restrictFunctor ⋙ Over.forget U)
            (fun W => W.ι) (fun i => Over.w (U.restrictFunctor.map i)) i B.unop x))))
      (zariskiRestrictionMap_naturality Y U u
        (U.restrictFunctor ⋙ Over.forget U) (fun W => W.ι)
        (fun i => Over.w (U.restrictFunctor.map i)) i)


end HodgeAtoms.Stack
