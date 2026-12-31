module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.stack_epi
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
import StacksFrontier.CategoryTheory.FiberedCategory.GrothendieckArrowAttachment
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "obj(" X "," T ")" => (StackInGroupoids.toSchPseudofunctor X).obj ⟨op T⟩
local notation "at(" f "," T ")" => (Pseudofunctor.StrongTrans.app f ⟨op T⟩).toFunctor
local notation "π(" f ")" => Pseudofunctor.CoGrothendieck.map f
local notation "sec(" E "," x ")" => (StackFiniteLocallyFreeModule.carrier E).val.obj (op x)
local notation "res(" E "," g "," s ")" => ((StackFiniteLocallyFreeModule.carrier E).val.map (Quiver.Hom.op g)).hom s

variable {B X : StackInGroupoids.{0}} (E : StackFiniteLocallyFreeModule B)
    (f : StackInGroupoids.Hom X B) (Z : ClosedSubstack X)

/-- On every test of the total space there is a finite tuple of sections of the bundle on the base spanning at all field points off the closed locus. -/
def QrrSpanning : Prop :=
  ∀ x : X.toSchPseudofunctor.CoGrothendieck,
    ∃ (I : Type) (_ : Finite I) (s : I → sec(E,π(f).obj x)),
      ∀ (K : Type) [Field K] (y : obj(X,Spec (.of K)))
        (a : (⟨Spec (.of K),y⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ x),
      (Z.openComplementObjects X).prop _ y →
      ∀ (z : obj(B,Spec (.of K)))
        (b : (⟨Spec (.of K),z⟩ : B.toSchPseudofunctor.CoGrothendieck) ⟶ π(f).obj x),
        b.base = a.base → Submodule.span Γ(Spec (.of K), ⊤)
          (Set.range fun i => (show sec(E,⟨Spec (.of K),z⟩) from res(E,b,s i))) = ⊤

/-- The criterion for spanning on the complement in terms of arrows from field tests. -/
theorem qrrSpanning_iff : QrrSpanning E f Z ↔
  ∀ x : X.toSchPseudofunctor.CoGrothendieck,
    ∃ (I : Type) (_ : Finite I) (s : I → sec(E,π(f).obj x)),
      ∀ (K : Type) [Field K] (y : obj(X,Spec (.of K)))
        (a : (⟨Spec (.of K),y⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ x),
      (Z.openComplementObjects X).prop _ y →
      ∀ (z : obj(B,Spec (.of K)))
        (b : (⟨Spec (.of K),z⟩ : B.toSchPseudofunctor.CoGrothendieck) ⟶ π(f).obj x),
        b.base = a.base → Submodule.span Γ(Spec (.of K), ⊤)
          (Set.range fun i => (show sec(E,⟨Spec (.of K),z⟩) from res(E,b,s i))) = ⊤ := Iff.rfl

/-- At an object of the open complement the spanning condition supplies global generators of the pulled back bundle. -/
theorem qrrSpanEpi (h : QrrSpanning E f Z) (x : X.toSchPseudofunctor.CoGrothendieck)
    (hx : (Z.openComplementObjects X).prop _ x.fiber) :
    ∃ (I : Type) (_ : Finite I) (φ : SheafOfModules.free I ⟶ (E.pullback (π(f).obj x)).obj), Epi φ := by
  obtain ⟨I,hI,s,hs⟩ := h x
  refine ⟨I,hI,qrrStackEpi E (π(f).obj x) s ?_⟩
  intro K _ g
  exact hs K _ (cartesianLift x.fiber g)
    (Pseudofunctor.ObjectProperty.IsClosedUnderMapObj.map_obj (P := Z.openComplementObjects X)
      hx g.op.toLoc) _ (cartesianLift (π(f).obj x).fiber g) rfl

/-- A natural system of sections on the total space forming a basis off the closed locus spans after each field test there. -/
theorem qrrFrameSpan {I : Type} [Finite I]
    (s : ∀ x, I → sec(E,π(f).obj x))
    (nat : ∀ {x y} (a : y ⟶ x) (i : I), res(E,π(f).map a,s x i) = s y i)
    (basis : ∀ y, (Z.openComplementObjects X).prop _ y.fiber →
      ∀ (z : B.toSchPseudofunctor.CoGrothendieck) (b : z ⟶ π(f).obj y),
        Submodule.span Γ(z.base, ⊤) (Set.range fun i => (show sec(E,z) from res(E,b,s y i))) = ⊤) :
    QrrSpanning E f Z := by
  intro x
  refine ⟨I,inferInstance,s x,?_⟩
  intro K _ y a hy z b hb
  let Y : X.toSchPseudofunctor.CoGrothendieck := ⟨Spec (.of K),y⟩
  let U : B.toSchPseudofunctor.CoGrothendieck := ⟨Spec (.of K),z⟩
  have : IsGroupoid (X.toSchPseudofunctor.obj ⟨op Y.base⟩) := X.isGroupoid _
  have hc := isStronglyCartesian_of_isIso_fiber a
  have hcart := isStronglyCartesian_map_map f a
  have hl : Functor.IsHomLift (forget B.toSchPseudofunctor) (𝟙 Y.base ≫ a.base) b := by
    rw [Category.id_comp, ← hb]
    exact Functor.IsHomLift.map b
  obtain ⟨l,_,eq⟩ := Stacks.CategoryTheory.Functor.exists_factor_of_isStronglyCartesian
    (𝟙 Y.base) a.base (π(f).map a) hcart b hl
  have he : (fun i => (show sec(E,U) from res(E,b,s x i))) =
      fun i => (show sec(E,U) from res(E,l,s Y i)) := by
    funext i
    rw [← eq, ← nat a i]
    change E.carrier.val.presheaf.map (Quiver.Hom.op (l ≫ π(f).map a)) (s x i) =
      E.carrier.val.presheaf.map l.op (E.carrier.val.presheaf.map (π(f).map a).op (s x i))
    rw [op_comp, CategoryTheory.Functor.map_comp]
    rfl
  rw [he]
  exact basis Y hy U l

end HodgeAtoms
