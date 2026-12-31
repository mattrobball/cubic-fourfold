module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_on_test

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false

local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "restriction(" F ", " f ")" => ((F).map (f).op.toLoc).toFunctor
local notation "scalarAction(" q ", " p ", " γ ", " T ", " s ")" =>
  scalarSectionOnTest q p T s ⋙ ((γ).app ⟨op T⟩).toFunctor

local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
set_option maxHeartbeats 500000 in
/-- The base comparison evaluated at a canonical scalar section. -/
def scalarOverAt {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom Z X) (p : StackInGroupoids.Hom X (schemeStack S))
    (γ : actionDomain X Z q p ⟶ Z.toSchPseudofunctor)
    (γOver : γ ≫ q ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p) q ≫ q)
    (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(Z, T)) :
    (atTest(q, T)).obj ((scalarAction(q, p, γ, T, s)).obj z) ⟶ (atTest(q, T)).obj z :=
  (γOver.hom.as.app ⟨op T⟩).toNatTrans.app ((scalarSectionOnTest q p T s).obj z)

/-- Pasting the section comparison with naturality of the action gives its
pullback comparison at the chosen object and scalar. -/
def scalarActionPullbackAt {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom Z X) (p : StackInGroupoids.Hom X (schemeStack S))
    (γ : actionDomain X Z q p ⟶ Z.toSchPseudofunctor)
    {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
    (comparison : restriction(Z.toSchPseudofunctor, f) ⋙ scalarSectionOnTest q p T' (f.appTop s) ≅
      scalarSectionOnTest q p T s ⋙ restriction(actionDomain X Z q p, f))
    (z : fibre(Z, T)) :
    (scalarAction(q, p, γ, T', f.appTop s)).obj (restriction(Z.toSchPseudofunctor, f).obj z) ⟶
      restriction(Z.toSchPseudofunctor, f).obj ((scalarAction(q, p, γ, T, s)).obj z) :=
  (atTest(γ, T')).map (comparison.hom.app z) ≫
    (γ.naturality f.op.toLoc).hom.toNatTrans.app ((scalarSectionOnTest q p T s).obj z)

/-- The unit comparison is a 2-cell over `X`, as one clause of the coherence conditions. Abbreviation for that clause, transparent by design so the inline form and the named form are definitionally equal. -/
abbrev coherentUnitOver {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S))
    (action : actionDomain X Z πZ πX ⟶ Z.toSchPseudofunctor)
    (action_over : action ≫ πZ ≅
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) πX) πZ ≫ πZ)
    (unitIso : ∀ T : Scheme.{u}, 𝟭 (fibre(Z, T)) ≅ scalarAction(πZ, πX, action, T, 1)) : Prop :=
  (∀ (T : Scheme.{u}) (z : fibre(Z, T)),
    atTest(πZ, T).map ((unitIso T).hom.app z) ≫
      scalarOverAt πZ πX action action_over T (1) (z) = 𝟙 _)

/-- The zero comparison is a 2-cell over `X`, as one clause of the coherence conditions. Abbreviation for that clause, transparent by design so the inline form and the named form are definitionally equal. -/
abbrev coherentZeroOver {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S))
    (zeroSection : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (zeroSection_over : zeroSection ≫ πZ ≅ 𝟙 X.toSchPseudofunctor)
    (action : actionDomain X Z πZ πX ⟶ Z.toSchPseudofunctor)
    (action_over : action ≫ πZ ≅
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) πX) πZ ≫ πZ)
    (zeroIso : ∀ T : Scheme.{u}, scalarAction(πZ, πX, action, T, 0) ≅
    (πZ.app ⟨op T⟩).toFunctor ⋙ (zeroSection.app ⟨op T⟩).toFunctor) : Prop :=
  (∀ (T : Scheme.{u}) (z : fibre(Z, T)),
    atTest(πZ, T).map ((zeroIso T).hom.app z) ≫
      (zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(πZ, T).obj z) =
        scalarOverAt πZ πX action action_over T (0) (z))

/-- The multiplication comparison is a 2-cell over `X`, as one clause of the coherence conditions. Abbreviation for that clause, transparent by design so the inline form and the named form are definitionally equal. -/
abbrev coherentMulOver {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S))
    (action : actionDomain X Z πZ πX ⟶ Z.toSchPseudofunctor)
    (action_over : action ≫ πZ ≅
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) πX) πZ ≫ πZ)
    (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
    scalarAction(πZ, πX, action, T, s * t) ≅
      scalarAction(πZ, πX, action, T, t) ⋙ scalarAction(πZ, πX, action, T, s)) : Prop :=
  (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (z : fibre(Z, T)),
    atTest(πZ, T).map ((assocIso T s t).hom.app z) ≫
      scalarOverAt πZ πX action action_over T (s) (scalarAction(πZ, πX, action, T, t).obj z) ≫
      scalarOverAt πZ πX action action_over T (t) (z) =
    scalarOverAt πZ πX action action_over T (s * t) (z))

/-- The unit triangle for the outer scalar, as one clause of the coherence conditions. Abbreviation for that clause, transparent by design so the inline form and the named form are definitionally equal. -/
abbrev coherentUnitTriangleOuter {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S))
    (action : actionDomain X Z πZ πX ⟶ Z.toSchPseudofunctor)
    (unitIso : ∀ T : Scheme.{u}, 𝟭 (fibre(Z, T)) ≅ scalarAction(πZ, πX, action, T, 1))
    (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
    scalarAction(πZ, πX, action, T, s * t) ≅
      scalarAction(πZ, πX, action, T, t) ⋙ scalarAction(πZ, πX, action, T, s)) : Prop :=
  (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(Z, T)),
    (assocIso T 1 s).hom.app z ≫ (unitIso T).inv.app
      (scalarAction(πZ, πX, action, T, s).obj z) =
      eqToHom (congrArg (fun c => scalarAction(πZ, πX, action, T, c).obj z) (one_mul s)))

/-- The unit triangle for the inner scalar, as one clause of the coherence conditions. Abbreviation for that clause, transparent by design so the inline form and the named form are definitionally equal. -/
abbrev coherentUnitTriangleInner {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S))
    (action : actionDomain X Z πZ πX ⟶ Z.toSchPseudofunctor)
    (unitIso : ∀ T : Scheme.{u}, 𝟭 (fibre(Z, T)) ≅ scalarAction(πZ, πX, action, T, 1))
    (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
    scalarAction(πZ, πX, action, T, s * t) ≅
      scalarAction(πZ, πX, action, T, t) ⋙ scalarAction(πZ, πX, action, T, s)) : Prop :=
  (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(Z, T)),
    (assocIso T s 1).hom.app z ≫
      scalarAction(πZ, πX, action, T, s).map ((unitIso T).inv.app z) =
      eqToHom (congrArg (fun c => scalarAction(πZ, πX, action, T, c).obj z) (mul_one s)))

/-- The associativity pentagon for a semigroup-indexed family of endofunctors. -/
@[no_expose] abbrev actionFunctorPentagon {R : Type*} [Semigroup R] {C : Type*} [Category C]
    (M : R → C ⥤ C) (a : ∀ s t, M (s * t) ≅ M t ⋙ M s) : Prop :=
  ∀ (r s t : R) (z : C),
    (a r (s * t)).hom.app z ≫ (M r).map ((a s t).hom.app z) =
      eqToHom (congrArg (fun q => (M q).obj z) (mul_assoc r s t).symm) ≫
        (a (r * s) t).hom.app z ≫ (a r s).hom.app ((M t).obj z)

/-- Build the named pentagon from its component equations. -/
theorem actionFunctorPentagon_intro {R : Type*} [Semigroup R] {C : Type*} [Category C]
    {M : R → C ⥤ C} {a : ∀ s t, M (s * t) ≅ M t ⋙ M s}
    (h : ∀ (r s t : R) (z : C),
      (a r (s * t)).hom.app z ≫ (M r).map ((a s t).hom.app z) =
        eqToHom (congrArg (fun q => (M q).obj z) (mul_assoc r s t).symm) ≫
          (a (r * s) t).hom.app z ≫ (a r s).hom.app ((M t).obj z)) :
    actionFunctorPentagon M a := h

/-- Read the component equation of a named pentagon. -/
theorem actionFunctorPentagon_at {R : Type*} [Semigroup R] {C : Type*} [Category C]
    {M : R → C ⥤ C} {a : ∀ s t, M (s * t) ≅ M t ⋙ M s}
    (h : actionFunctorPentagon M a) (r s t : R) (z : C) :
    (a r (s * t)).hom.app z ≫ (M r).map ((a s t).hom.app z) =
      eqToHom (congrArg (fun q => (M q).obj z) (mul_assoc r s t).symm) ≫
        (a (r * s) t).hom.app z ≫ (a r s).hom.app ((M t).obj z) := h r s t z

/-- Endofunctor comparisons on a thin category satisfy the pentagon. -/
theorem actionFunctorPentagon_thin {R : Type*} [Semigroup R] {C : Type*} [Category C]
    (M : R → C ⥤ C) (a : ∀ s t, M (s * t) ≅ M t ⋙ M s)
    (h : ∀ {x y : C} (f g : x ⟶ y), f = g) : actionFunctorPentagon M a :=
  actionFunctorPentagon_intro (fun _ _ _ _ => h _ _)

/-- The associativity pentagon, as one clause of the coherence conditions. Abbreviation for that clause, transparent by design so the inline form and the named form are definitionally equal. -/
abbrev coherentAssocPentagon {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S))
    (action : actionDomain X Z πZ πX ⟶ Z.toSchPseudofunctor)
    (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
    scalarAction(πZ, πX, action, T, s * t) ≅
      scalarAction(πZ, πX, action, T, t) ⋙ scalarAction(πZ, πX, action, T, s)) : Prop :=
  ∀ T : Scheme.{u},
    actionFunctorPentagon (fun s => scalarAction(πZ, πX, action, T, s)) (assocIso T)

/-- The scalar-section comparison is the identity in its `Z`-coordinate, as one clause of the
coherence conditions. Abbreviation for that clause, transparent by design so the inline form and the named form are definitionally equal. -/
abbrev coherentRestrictSectionIdentity {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S))
    (restrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
    restriction(Z.toSchPseudofunctor, f) ⋙ scalarSectionOnTest πZ πX T' (f.appTop s) ≅
      scalarSectionOnTest πZ πX T s ⋙ restriction(actionDomain X Z πZ πX, f)) : Prop :=
  (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
    (z : fibre(Z, T)), ((restrictSection f s).hom.app z).snd = 𝟙 _)

/-- The unit comparison respects restriction, as one clause of the coherence conditions. Abbreviation for that clause, transparent by design so the inline form and the named form are definitionally equal. -/
abbrev coherentUnitRestrict {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S))
    (action : actionDomain X Z πZ πX ⟶ Z.toSchPseudofunctor)
    (unitIso : ∀ T : Scheme.{u}, 𝟭 (fibre(Z, T)) ≅ scalarAction(πZ, πX, action, T, 1))
    (restrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
    restriction(Z.toSchPseudofunctor, f) ⋙ scalarSectionOnTest πZ πX T' (f.appTop s) ≅
      scalarSectionOnTest πZ πX T s ⋙ restriction(actionDomain X Z πZ πX, f)) : Prop :=
  (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (z : fibre(Z, T)),
    let u := restriction(Z.toSchPseudofunctor, f)
    let pullAction := fun s : Γ(T, ⊤) =>
      scalarActionPullbackAt πZ πX action f s (restrictSection f s)
    (unitIso T').hom.app (u.obj z) ≫
      eqToHom (congrArg (fun c => scalarAction(πZ, πX, action, T', c).obj (u.obj z))
        (map_one f.appTop.hom).symm) ≫ pullAction 1 z = u.map ((unitIso T).hom.app z))

/-- The zero comparison respects restriction, as one clause of the coherence conditions. Abbreviation for that clause, transparent by design so the inline form and the named form are definitionally equal. -/
abbrev coherentZeroRestrict {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S))
    (zeroSection : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (action : actionDomain X Z πZ πX ⟶ Z.toSchPseudofunctor)
    (zeroIso : ∀ T : Scheme.{u}, scalarAction(πZ, πX, action, T, 0) ≅
    (πZ.app ⟨op T⟩).toFunctor ⋙ (zeroSection.app ⟨op T⟩).toFunctor)
    (restrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
    restriction(Z.toSchPseudofunctor, f) ⋙ scalarSectionOnTest πZ πX T' (f.appTop s) ≅
      scalarSectionOnTest πZ πX T s ⋙ restriction(actionDomain X Z πZ πX, f)) : Prop :=
  (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (z : fibre(Z, T)),
    let u := restriction(Z.toSchPseudofunctor, f)
    let pullAction := scalarActionPullbackAt πZ πX action f 0 (restrictSection f 0) z
    eqToHom (congrArg (fun c => scalarAction(πZ, πX, action, T', c).obj (u.obj z))
        (map_zero f.appTop.hom).symm) ≫ pullAction ≫ u.map ((zeroIso T).hom.app z) =
      (zeroIso T').hom.app (u.obj z) ≫
        ((πZ ≫ zeroSection).naturality f.op.toLoc).hom.toNatTrans.app z)

/-- The multiplication comparison respects restriction, as one clause of the coherence conditions. Abbreviation for that clause, transparent by design so the inline form and the named form are definitionally equal. -/
abbrev coherentMulRestrict {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S))
    (action : actionDomain X Z πZ πX ⟶ Z.toSchPseudofunctor)
    (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
    scalarAction(πZ, πX, action, T, s * t) ≅
      scalarAction(πZ, πX, action, T, t) ⋙ scalarAction(πZ, πX, action, T, s))
    (restrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
    restriction(Z.toSchPseudofunctor, f) ⋙ scalarSectionOnTest πZ πX T' (f.appTop s) ≅
      scalarSectionOnTest πZ πX T s ⋙ restriction(actionDomain X Z πZ πX, f)) : Prop :=
  (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s t : Γ(T, ⊤))
    (z : fibre(Z, T)),
    let u := restriction(Z.toSchPseudofunctor, f)
    let pullAction := fun s : Γ(T, ⊤) =>
      scalarActionPullbackAt πZ πX action f s (restrictSection f s)
    (assocIso T' (f.appTop s) (f.appTop t)).hom.app (u.obj z) ≫
      scalarAction(πZ, πX, action, T', f.appTop s).map (pullAction t z) ≫
      pullAction s (scalarAction(πZ, πX, action, T, t).obj z) =
    eqToHom (congrArg (fun c => scalarAction(πZ, πX, action, T', c).obj (u.obj z))
      (map_mul f.appTop.hom s t).symm) ≫ pullAction (s * t) z ≫ u.map ((assocIso T s t).hom.app z))

/-- Compatibility of the pointwise multiplication, unit, zero and scalar restriction
comparisons for a pointed affine-line action. -/
def coherentComparisons {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S))
    (zeroSection : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (zeroSection_over : zeroSection ≫ πZ ≅ 𝟙 X.toSchPseudofunctor)
    (action : actionDomain X Z πZ πX ⟶ Z.toSchPseudofunctor)
    (action_over : action ≫ πZ ≅
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) πX) πZ ≫ πZ)
    (unitIso : ∀ T : Scheme.{u}, 𝟭 (fibre(Z, T)) ≅ scalarAction(πZ, πX, action, T, 1))
    (zeroIso : ∀ T : Scheme.{u}, scalarAction(πZ, πX, action, T, 0) ≅
    (πZ.app ⟨op T⟩).toFunctor ⋙ (zeroSection.app ⟨op T⟩).toFunctor)
    (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
    scalarAction(πZ, πX, action, T, s * t) ≅
      scalarAction(πZ, πX, action, T, t) ⋙ scalarAction(πZ, πX, action, T, s))
    (restrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
    restriction(Z.toSchPseudofunctor, f) ⋙ scalarSectionOnTest πZ πX T' (f.appTop s) ≅
      scalarSectionOnTest πZ πX T s ⋙ restriction(actionDomain X Z πZ πX, f)) : Prop :=
  coherentUnitOver X Z πZ πX action action_over unitIso ∧
  coherentZeroOver X Z πZ πX zeroSection zeroSection_over action action_over zeroIso ∧
  coherentMulOver X Z πZ πX action action_over assocIso ∧
  coherentUnitTriangleOuter X Z πZ πX action unitIso assocIso ∧
  coherentUnitTriangleInner X Z πZ πX action unitIso assocIso ∧
  (∀ T : Scheme.{u},
    actionFunctorPentagon (fun s => scalarAction(πZ, πX, action, T, s)) (assocIso T)) ∧
  coherentRestrictSectionIdentity X Z πZ πX restrictSection ∧
  coherentUnitRestrict X Z πZ πX action unitIso restrictSection ∧
  coherentZeroRestrict X Z πZ πX zeroSection action zeroIso restrictSection ∧
  coherentMulRestrict X Z πZ πX action assocIso restrictSection

set_option maxHeartbeats 500000 in
/-- A pointed contracting affine-line action over a scheme, for arbitrary scalars on each test. -/
structure PointedContractingA1Action {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S)) where
  /-- The zero section over `X`. -/
  zeroSection : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor
  /-- The composite of the zero section and projection is isomorphic to the identity. -/
  zeroSection_over : zeroSection ≫ πZ ≅ 𝟙 X.toSchPseudofunctor
  /-- The action on the relative affine-line product. -/
  action : actionDomain X Z πZ πX ⟶ Z.toSchPseudofunctor
  /-- The action commutes with projection to `X`. -/
  action_over : action ≫ πZ ≅
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) πX) πZ ≫ πZ
  /-- The unit comparison in each test fibre. -/
  unitIso : ∀ T : Scheme.{u}, 𝟭 (fibre(Z, T)) ≅ scalarAction(πZ, πX, action, T, 1)
  /-- The zero comparison in each test fibre. -/
  zeroIso : ∀ T : Scheme.{u}, scalarAction(πZ, πX, action, T, 0) ≅
    (πZ.app ⟨op T⟩).toFunctor ⋙ (zeroSection.app ⟨op T⟩).toFunctor
  /-- The associative comparison for all scalar functions, in diagrammatic order. -/
  assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
    scalarAction(πZ, πX, action, T, s * t) ≅
      scalarAction(πZ, πX, action, T, t) ⋙ scalarAction(πZ, πX, action, T, s)
  /-- The section for the pulled-back scalar is identified with the pullback of the scalar
  section, as a natural isomorphism of functors to the action domain. -/
  restrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
    restriction(Z.toSchPseudofunctor, f) ⋙ scalarSectionOnTest πZ πX T' (f.appTop s) ≅
      scalarSectionOnTest πZ πX T s ⋙ restriction(actionDomain X Z πZ πX, f)
  /-- The comparisons are coherent over `X`, in scalar multiplication and under restriction. -/
  coherence : coherentComparisons X Z πZ πX zeroSection zeroSection_over action action_over unitIso zeroIso assocIso restrictSection

end HodgeAtoms.Cones
