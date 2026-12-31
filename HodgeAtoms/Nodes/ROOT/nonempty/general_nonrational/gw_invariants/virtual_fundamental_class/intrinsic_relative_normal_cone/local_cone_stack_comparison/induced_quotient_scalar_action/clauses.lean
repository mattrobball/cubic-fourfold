module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- The comparison isomorphisms between the scalar action on included fibres and the chosen scalar functors. -/
abbrev IsInducedQuotientScalarActionCompare {S : Scheme.{u}} {Q₁ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
    {Z : StackInGroupoids.{u}} {πZ : StackInGroupoids.Hom Z (schemeStack S)}
    (act₁ : Cones.PointedContractingA1Action (schemeStack S) Z πZ (HodgeAtoms.schemeStackMap (𝟙 S)))
    (Fib : ∀ T : Over S, Q₁.obj ⟨op T⟩ ⥤ Z.toSchPseudofunctor.obj ⟨op T.left⟩)
    (s : ∀ T : Over S, Γ(T.left, ⊤) → Q₁.obj ⟨op T⟩ ⥤ Q₁.obj ⟨op T⟩) :=
  ∀ (T : Over S) (r : Γ(T.left, ⊤)), Fib T ⋙ (Cones.scalarSectionOnTest πZ
    (HodgeAtoms.schemeStackMap (𝟙 S)) T.left r ⋙ (act₁.action.app ⟨op T.left⟩).toFunctor) ≅
      s T r ⋙ Fib T

/-- The two sliced maps are multiplication by the pulled-back scalar on linear forms. -/
def IsInducedQuotientScalarActionScales {S : Scheme.{u}}
    {A₁ B₁ : Sheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u}}
    {M N : S.Modules}
    (e₁ : A₁.obj ⋙ forget AddCommGrpCat ≅ LinearForms M (𝟙_ (Scheme.Modules S)))
    (e₂ : B₁.obj ⋙ forget AddCommGrpCat ≅ LinearForms N (𝟙_ (Scheme.Modules S)))
    (a : ∀ T : Over S, Γ(T.left, ⊤) →
      (((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj A₁ ⟶
        ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj A₁))
    (b : ∀ T : Over S, Γ(T.left, ⊤) →
      (((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj B₁ ⟶
        ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj B₁)) : Prop :=
      let J := Scheme.fppfTopology.over S
      let O := 𝟙_ (Scheme.Modules S)
      let Slice := fun T : Over S => J.overPullback AddCommGrpCat.{u} T
      let Scales := fun (P : S.Modules) (G : Sheaf J AddCommGrpCat.{u})
          (e : G.obj ⋙ forget AddCommGrpCat ≅ LinearForms P O)
          (T : Over S) (r : Γ(T.left, ⊤)) (f : (Slice T).obj G ⟶ (Slice T).obj G) =>
        ∀ (L : Over T) (x : ((Slice T).obj G).obj.obj (op L)),
          let y := show (PB L.left).obj P ⟶ (PB L.left).obj O from
            e.hom.app (op L.left) x
          e.hom.app (op L.left) (f.hom.app (op L) x) =
            y ≫ Scheme.Modules.globalSectionsSmul ((PB L.left).obj O) (L.hom.left.appTop r)
      ∀ T r, Scales M A₁ e₁ T r (a T r) ∧ Scales N B₁ e₂ T r (b T r)

set_option backward.isDefEq.respectTransparency false in
/-- The comparisons carry the unit cell of the action to that of scalar pushforward. -/
def IsInducedQuotientScalarActionUnit {S : Scheme.{u}}
    {Q₁ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
    {A₁ B₁ : Sheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u}}
    {d₁ : A₁ ⟶ B₁}
    (ι : Q₁ ⟶ abelianQuotientStack (Scheme.fppfTopology.over S) A₁ B₁ d₁)
    [∀ T : Over S, HasWeakSheafify ((Scheme.fppfTopology.over S).over T) (Type u)]
    [∀ T : Over S, ((Scheme.fppfTopology.over S).over T).WEqualsLocallyBijective (Type u)]
    {Z : StackInGroupoids.{u}} {πZ : StackInGroupoids.Hom Z (schemeStack S)}
    (act₁ : Cones.PointedContractingA1Action (schemeStack S) Z πZ
      (HodgeAtoms.schemeStackMap (𝟙 S)))
    (Fib : ∀ T : Over S, Q₁.obj ⟨op T⟩ ⥤ Z.toSchPseudofunctor.obj ⟨op T.left⟩)
    (a : ∀ T : Over S, Γ(T.left, ⊤) →
      (((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj A₁ ⟶
        ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj A₁))
    (b : ∀ T : Over S, Γ(T.left, ⊤) →
      (((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj B₁ ⟶
        ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj B₁))
    (comm : ∀ T r, ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).map d₁ ≫ b T r =
      a T r ≫ ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).map d₁)
    (s : ∀ T : Over S, Γ(T.left, ⊤) → Q₁.obj ⟨op T⟩ ⥤ Q₁.obj ⟨op T⟩)
    (hs : ∀ T r, s T r ⋙ (ι.app ⟨op T⟩).toFunctor =
      (ι.app ⟨op T⟩).toFunctor ⋙ QuotientObject.pushforward (a T r) (b T r) (comm T r))
    (compare : IsInducedQuotientScalarActionCompare act₁ Fib s) : Prop :=
  let J := Scheme.fppfTopology.over S
  let Slice := fun T : Over S => J.overPullback AddCommGrpCat.{u} T
  let Inc := fun (T : Over S) => (ι.app ⟨op T⟩).toFunctor
  let Push := fun T r => QuotientObject.pushforward (a T r) (b T r) (comm T r)
  ∀ T,
    let coherence := QuotientObject.pushforward_coherence (J := J.over T)
    ∃ (h₁ : Push T 1 = QuotientObject.pushforward (𝟙 _) (𝟙 _)
        (by simp : (Slice T).map d₁ ≫ 𝟙 _ = 𝟙 _ ≫ (Slice T).map d₁))
      (unit : 𝟭 (Q₁.obj ⟨op T⟩) ≅ s T 1),
      Functor.isoWhiskerRight unit (Inc T) ≪≫ eqToIso (hs T 1) =
        Functor.isoWhiskerLeft (Inc T) (coherence.choose ((Slice T).map d₁)).symm ≪≫
          Functor.isoWhiskerLeft (Inc T) (eqToIso h₁.symm) ∧
      ∀ x : Q₁.obj ⟨op T⟩,
        (act₁.unitIso T.left).hom.app ((Fib T).obj x) ≫
          (compare T 1).hom.app x = (Fib T).map (unit.hom.app x)

set_option backward.isDefEq.respectTransparency false in
/-- The comparisons carry the multiplication cell of the action to that of scalar pushforward. -/
def IsInducedQuotientScalarActionMul {S : Scheme.{u}}
    {Q₁ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
    {A₁ B₁ : Sheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u}}
    {d₁ : A₁ ⟶ B₁}
    (ι : Q₁ ⟶ abelianQuotientStack (Scheme.fppfTopology.over S) A₁ B₁ d₁)
    [∀ T : Over S, HasWeakSheafify ((Scheme.fppfTopology.over S).over T) (Type u)]
    [∀ T : Over S, ((Scheme.fppfTopology.over S).over T).WEqualsLocallyBijective (Type u)]
    {Z : StackInGroupoids.{u}} {πZ : StackInGroupoids.Hom Z (schemeStack S)}
    (act₁ : Cones.PointedContractingA1Action (schemeStack S) Z πZ
      (HodgeAtoms.schemeStackMap (𝟙 S)))
    (Fib : ∀ T : Over S, Q₁.obj ⟨op T⟩ ⥤ Z.toSchPseudofunctor.obj ⟨op T.left⟩)
    (a : ∀ T : Over S, Γ(T.left, ⊤) →
      (((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj A₁ ⟶
        ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj A₁))
    (b : ∀ T : Over S, Γ(T.left, ⊤) →
      (((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj B₁ ⟶
        ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj B₁))
    (comm : ∀ T r, ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).map d₁ ≫ b T r =
      a T r ≫ ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).map d₁)
    (s : ∀ T : Over S, Γ(T.left, ⊤) → Q₁.obj ⟨op T⟩ ⥤ Q₁.obj ⟨op T⟩)
    (hs : ∀ T r, s T r ⋙ (ι.app ⟨op T⟩).toFunctor =
      (ι.app ⟨op T⟩).toFunctor ⋙ QuotientObject.pushforward (a T r) (b T r) (comm T r))
    (compare : IsInducedQuotientScalarActionCompare act₁ Fib s) : Prop :=
  let J := Scheme.fppfTopology.over S
  let Inc := fun (T : Over S) => (ι.app ⟨op T⟩).toFunctor
  let Push := fun T r => QuotientObject.pushforward (a T r) (b T r) (comm T r)
  ∀ (T : Over S) (r t : Γ(T.left, ⊤)),
    let coherence := QuotientObject.pushforward_coherence (J := J.over T)
    ∃ (hm : Push T (r * t) = QuotientObject.pushforward (a T t ≫ a T r)
        (b T t ≫ b T r) (by rw [← Category.assoc, comm T t,
          Category.assoc, comm T r, Category.assoc]))
      (mul : s T (r * t) ≅ s T t ⋙ s T r),
      (eqToIso (hs T (r * t))).symm ≪≫ Functor.isoWhiskerRight mul (Inc T) ≪≫
        Functor.isoWhiskerLeft (s T t) (eqToIso (hs T r)) ≪≫
        Functor.isoWhiskerRight (eqToIso (hs T t)) (Push T r) =
          Functor.isoWhiskerLeft (Inc T) (eqToIso hm ≪≫
            coherence.choose_spec.choose (a T t) (b T t) (comm T t)
              (a T r) (b T r) (comm T r)) ∧
      ∀ x : Q₁.obj ⟨op T⟩, (act₁.assocIso T.left r t).hom.app ((Fib T).obj x) ≫
          ((Cones.scalarSectionOnTest πZ (HodgeAtoms.schemeStackMap (𝟙 S)) T.left r ⋙ (act₁.action.app ⟨op T.left⟩).toFunctor)).map ((compare T t).hom.app x) ≫ (compare T r).hom.app ((s T t).obj x) =
        (compare T (r * t)).hom.app x ≫ (Fib T).map (mul.hom.app x)

set_option backward.isDefEq.respectTransparency false in
/-- The zero comparison contracts to a trivialized object at the zero section. -/
def IsInducedQuotientScalarActionZero {S : Scheme.{u}}
    {Q₁ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
    [∀ T, LocallySmall.{u} (Q₁.obj T)]
    {A₁ B₁ : Sheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u}}
    {d₁ : A₁ ⟶ B₁}
    (ι : Q₁ ⟶ abelianQuotientStack (Scheme.fppfTopology.over S) A₁ B₁ d₁)
    [∀ T : Over S, HasWeakSheafify ((Scheme.fppfTopology.over S).over T) (Type u)]
    [∀ T : Over S, ((Scheme.fppfTopology.over S).over T).WEqualsLocallyBijective (Type u)]
    (isGroupoid₁ : ∀ T : (Over S)ᵒᵖ, IsGroupoid ((Pseudofunctor.shrinkHoms Q₁ :
      LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}).obj ⟨T⟩))
    (isStack₁ : (Pseudofunctor.shrinkHoms Q₁ :
      LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}).IsStack (Scheme.fppfTopology.over S))
    (act₁ : Cones.PointedContractingA1Action (schemeStack S)
      (StackOver.ofSlice (Pseudofunctor.shrinkHoms Q₁) isGroupoid₁ isStack₁).X
      (StackOver.ofSlice (Pseudofunctor.shrinkHoms Q₁) isGroupoid₁ isStack₁).toBase
      (HodgeAtoms.schemeStackMap (𝟙 S)))
    (a : ∀ T : Over S, Γ(T.left, ⊤) →
      (((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj A₁ ⟶
        ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj A₁))
    (b : ∀ T : Over S, Γ(T.left, ⊤) →
      (((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj B₁ ⟶
        ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj B₁))
    (comm : ∀ T r, ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).map d₁ ≫ b T r =
      a T r ≫ ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).map d₁)
    (s : ∀ T : Over S, Γ(T.left, ⊤) → Q₁.obj ⟨op T⟩ ⥤ Q₁.obj ⟨op T⟩)
    (hs : ∀ T r, s T r ⋙ (ι.app ⟨op T⟩).toFunctor =
      (ι.app ⟨op T⟩).toFunctor ⋙ QuotientObject.pushforward (a T r) (b T r) (comm T r))
    (compare : IsInducedQuotientScalarActionCompare act₁ (fun T => ShrinkHoms.functor (Q₁.obj ⟨op T⟩) ⋙ inclFibre (F := (Pseudofunctor.shrinkHoms Q₁ :
      LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})) T.left T.hom) s) : Prop :=
  let Fib : ∀ T : Over S, Q₁.obj ⟨op T⟩ ⥤ (StackOver.ofSlice (Pseudofunctor.shrinkHoms Q₁)
      isGroupoid₁ isStack₁).X.toSchPseudofunctor.obj ⟨op T.left⟩ :=
    fun T => ShrinkHoms.functor (Q₁.obj ⟨op T⟩) ⋙ inclFibre (F := (Pseudofunctor.shrinkHoms Q₁ :
      LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})) T.left T.hom
  let J := Scheme.fppfTopology.over S
  let Inc := fun (T : Over S) => (ι.app ⟨op T⟩).toFunctor
  let Push := fun T r => QuotientObject.pushforward (a T r) (b T r) (comm T r)
  let point := fun {T : Scheme.{u}} (g : T ⟶ S) =>
    (show (schemeStack S).toSchPseudofunctor.obj ⟨op T⟩ from
      (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (T ⟶ S))))
  ∀ T,
    ∃ (z : Q₁.obj ⟨op T⟩)
      (trivial : QuotientObject.Trivialization J A₁ B₁ d₁ T ((Inc T).obj z) 0)
      (zero : s T 0 ≅ (Functor.const _).obj z)
      (zeroSection : (Fib T).obj z ≅
        (act₁.zeroSection.app ⟨op T.left⟩).toFunctor.obj (point T.hom)),
      (∀ (x : Q₁.obj ⟨op T⟩) (W : Over T)
        (y : ((Inc T).obj x).torsor.sheaf.obj.obj (op W)),
        let ambientZero : Inc T ⋙ Push T 0 ≅ (Functor.const _).obj ((Inc T).obj z) :=
          (eqToIso (hs T 0)).symm ≪≫ Functor.isoWhiskerRight zero (Inc T) ≪≫
            Functor.constComp (Q₁.obj ⟨op T⟩) z (Inc T)
        (ambientZero.hom.app x).toIso.hom.hom.hom.app (op W)
          ((((Inc T).obj x).torsor.toMap
            ((abelianSheafToGrpSheaf (J.over T)).map (a T 0))).hom.app (op W) y) =
          trivial.iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (A₁.over T) (op W) (Multiplicative.ofAdd 0))) ∧
      ∀ x : Q₁.obj ⟨op T⟩,
        (act₁.zeroIso T.left).hom.app ((Fib T).obj x) =
          (compare T 0).hom.app x ≫ (Fib T).map (zero.hom.app x) ≫ zeroSection.hom

set_option backward.isDefEq.respectTransparency false in
/-- The comparisons commute with restriction along maps of tests. -/
def IsInducedQuotientScalarActionRestrict {S : Scheme.{u}}
    {Q₁ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
    {A₁ B₁ : Sheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u}}
    {d₁ : A₁ ⟶ B₁}
    (ι : Q₁ ⟶ abelianQuotientStack (Scheme.fppfTopology.over S) A₁ B₁ d₁)
    [∀ T : Over S, HasWeakSheafify ((Scheme.fppfTopology.over S).over T) (Type u)]
    [∀ T : Over S, ((Scheme.fppfTopology.over S).over T).WEqualsLocallyBijective (Type u)]
    {Z : StackInGroupoids.{u}} {πZ : StackInGroupoids.Hom Z (schemeStack S)}
    (act₁ : Cones.PointedContractingA1Action (schemeStack S) Z πZ
      (HodgeAtoms.schemeStackMap (𝟙 S)))
    (Fib : ∀ T : Over S, Q₁.obj ⟨op T⟩ ⥤ Z.toSchPseudofunctor.obj ⟨op T.left⟩)
    (a : ∀ T : Over S, Γ(T.left, ⊤) →
      (((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj A₁ ⟶
        ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj A₁))
    (b : ∀ T : Over S, Γ(T.left, ⊤) →
      (((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj B₁ ⟶
        ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj B₁))
    (comm : ∀ T r, ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).map d₁ ≫ b T r =
      a T r ≫ ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).map d₁)
    (s : ∀ T : Over S, Γ(T.left, ⊤) → Q₁.obj ⟨op T⟩ ⥤ Q₁.obj ⟨op T⟩)
    (hs : ∀ T r, s T r ⋙ (ι.app ⟨op T⟩).toFunctor =
      (ι.app ⟨op T⟩).toFunctor ⋙ QuotientObject.pushforward (a T r) (b T r) (comm T r))
    (compare : IsInducedQuotientScalarActionCompare act₁ Fib s) : Prop :=
  let J := Scheme.fppfTopology.over S
  let πX := HodgeAtoms.schemeStackMap (𝟙 S)
  let Γ₀ := fun T : Over S => Γ(T.left, ⊤)
  let Inc := fun (T : Over S) => (ι.app ⟨op T⟩).toFunctor
  let Push := fun T r => QuotientObject.pushforward (a T r) (b T r) (comm T r)
  ∀ {T T' : Over S} (f : T' ⟶ T) (r : Γ₀ T),
    let u := (Q₁.map f.op.toLoc).toFunctor
    let uZ := (Z.toSchPseudofunctor.map f.left.op.toLoc).toFunctor
    let pull := QuotientObject.pullbackFunctor J A₁ B₁ d₁ f
    let r' := f.left.appTop r
    ∃ (pullFibre : Fib T ⋙ uZ ≅ u ⋙ Fib T')
      (restrict : u ⋙ s T' r' ≅ s T r ⋙ u),
      (∀ x : Q₁.obj ⟨op T⟩, ∃ hx : uZ.obj ((Fib T).obj x) =
          (Fib T').obj (u.obj x), pullFibre.hom.app x = eqToHom hx) ∧
      (∀ (x : Q₁.obj ⟨op T⟩) (W : Over T')
        (y : ((pull.obj ((Inc T).obj x)).torsor.sheaf.obj.obj (op W))),
        let ambientRestriction : Inc T ⋙ pull ⋙ Push T' r' ≅ Inc T ⋙ Push T r ⋙ pull :=
          Functor.isoWhiskerRight (Cat.Hom.toNatIso (ι.naturality f.op.toLoc)).symm
            (Push T' r') ≪≫
          Functor.isoWhiskerLeft u (eqToIso (hs T' r')).symm ≪≫
          Functor.isoWhiskerRight restrict (Inc T') ≪≫
          Functor.isoWhiskerLeft (s T r) (Cat.Hom.toNatIso (ι.naturality f.op.toLoc)) ≪≫
          Functor.isoWhiskerRight (eqToIso (hs T r)) pull
        (ambientRestriction.hom.app x).toIso.hom.hom.hom.app (op W)
          (((pull.obj ((Inc T).obj x)).torsor.toMap
            ((abelianSheafToGrpSheaf (J.over T')).map (a T' r'))).hom.app (op W) y) =
          ((((Inc T).obj x).torsor.toMap
            ((abelianSheafToGrpSheaf (J.over T)).map (a T r))).hom.app
              (op ((Over.map f).obj W))) y) ∧
      ∀ x : Q₁.obj ⟨op T⟩, Cones.scalarActionPullbackAt πZ πX act₁.action f.left r
          (act₁.restrictSection f.left r) ((Fib T).obj x) ≫
          uZ.map ((compare T r).hom.app x) ≫ pullFibre.hom.app ((s T r).obj x) =
        ((Cones.scalarSectionOnTest πZ (HodgeAtoms.schemeStackMap (𝟙 S)) T'.left r' ⋙ (act₁.action.app ⟨op T'.left⟩).toFunctor)).map (pullFibre.hom.app x) ≫ (compare T' r').hom.app (u.obj x) ≫
          (Fib T').map (restrict.hom.app x)

end HodgeAtoms.Stack
