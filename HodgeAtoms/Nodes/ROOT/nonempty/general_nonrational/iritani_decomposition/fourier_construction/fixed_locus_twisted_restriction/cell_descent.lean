module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.infinite_label
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.detect_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.line_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cell_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scalar_descent
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option cleanup.letToHave false
set_option quotPrecheck false
variable {k : Type} [Field k]
attribute [local instance 2000] instIsNoetherianRingOfIsArtinianRing instIsDomain FiniteDimensional.finiteDimensional_self
local notation "S" => Spec (CommRingCat.of k)
local notation "G" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))

attribute [local irreducible] stackActionQuotientSlicePresentation


/-- A line comes from the base if it is isomorphic to the pullback of a line. -/
abbrev bigJFixed_LineFromBase {A D : StackInGroupoids.{0}} (p : StackInGroupoids.Hom A D)
    (L : StackFiniteLocallyFreeModule A) : Prop :=
    ∃ B : StackFiniteLocallyFreeModule D, (∀ z, ∀ t : z.base, (B.pullback z).rank t = 1) ∧
      Nonempty (L.carrier ≅ (stackFiniteLocallyFree_pullback p B).carrier)

/-- A single labelled cell whose scalar separates characters suffices for descent. -/
theorem bigJFixed_cell_descent (F : FppfSliceStack (Spec (.of k))) (test : ∀ {A : StackInGroupoids.{0}} (L B : StackFiniteLocallyFreeModule A)
    (_e : L.carrier ≅ B.carrier) (x : A.toSchPseudofunctor.obj ⟨op S⟩),
    let z : A.toSchPseudofunctor.CoGrothendieck := ⟨S,x⟩
    ∀ (_ : ∀ t, (L.pullback z).rank t = 1) (a : z ⟶ z) (ha : a.base = 𝟙 S) (r : Γ(S, ⊤)) (m : ℕ),
    bigJFixed_scalar_action B a ha r →
    (∀ s, (fun t => L.carrier.val.map a.op t)^[m] s = s) → r ^ m = 1)
    (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    [instConn : ConnectedSpace (StackPoints (StackOver.ofSlice F.val F.property.1 F.property.2).X)] {desc : _}
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F (trivialCoherentAction (yonedaGrp.obj G) F.val) (𝟙 _) desc)
    (L : StackFiniteLocallyFreeModule (stackActionQuotient G F (trivialCoherentAction (yonedaGrp.obj G) F.val)).X)
    (hL : ∀ z, ∀ t : z.base, (L.pullback z).rank t = 1)

    (T : Grp (Over S)) (e : T ≅ G)
    (w : StackActionQuotientLabelledCellWitness G F T e
      (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice F.val F.property.1 F.property.2))
      (trivialDmStackGroupAction T F).smul rfl rfl)
    (b : (StackOver.ofSlice F.val F.property.1 F.property.2).X.toSchPseudofunctor.obj ⟨op S⟩)
    (a : (schemeOverStack T.X).X.toSchPseudofunctor.obj ⟨op S⟩) (i : ((schemeOverStack T.X).toBase.app ⟨op S⟩).toFunctor.obj a ≅
      ((StackOver.ofSlice F.val F.property.1 F.property.2).toBase.app ⟨op S⟩).toFunctor.obj b)
    (hx : Over.mk (𝟙 S) = b.1.base) (m : ℕ) :
    let g : b.1.base ⟶ (G).X := (((yonedaGrp.map e.hom).app (op b.1.base)).hom
      (sliceExtensionActionGroupPoint (T := T) (F := F.val) F.property.1 F.property.2 S ⟨a,b,i⟩))⁻¹
    let split := (splitTorusOverSpecIso k (ULift.{0} (Fin 1))).symm
    (∀ χ, (charUnit split χ (eqToHom hx ≫ g)).val ^ m = 1 → χ = 0) →
    (∀ s, (fun t => L.carrier.val.map ((Pseudofunctor.CoGrothendieck.ι _ S).map
      (labelledCellArrow (k := k) F T e w S b a i)).op t)^[m] s = s) →
    bigJFixed_LineFromBase (A := (stackActionQuotient G F (trivialCoherentAction (yonedaGrp.obj G) F.val)).X)
      (D := (StackOver.ofSlice F.val F.property.1 F.property.2).X) (trivialActionQuotientProjection G F desc hd).left L :=
  fun det => bigJFixed_scalar_descent (k := k) test L hL
    (trivialActionQuotientProjection G F desc hd)
    (stackActionQuotientForget G F (trivialCoherentAction (yonedaGrp.obj G) F.val))
    (torusCharacterLine (splitTorusOverSpecIso k (ULift.{0} (Fin 1))).symm)
    (bigJFixed_line_decomposition k F hF hd L hL)
    (stackActionQuotientAtlasMap G F (trivialCoherentAction (yonedaGrp.obj G) F.val)).left
    b (labelledCellArrow (k := k) F T e w S b a i)
    (fun χ => (charUnit (splitTorusOverSpecIso k (ULift.{0} (Fin 1))).symm χ
      (eqToHom hx ≫ (((yonedaGrp.map e.hom).app (op b.1.base)).hom
        (sliceExtensionActionGroupPoint (T := T) (F := F.val) F.property.1 F.property.2 S ⟨a,b,i⟩))⁻¹)).val)
    m det (fun B χ => bigJFixed_cell_scalar (k := k) F T e w hd B
      (splitTorusOverSpecIso k (ULift.{0} (Fin 1))).symm χ S b a i (𝟙 S) hx)
end HodgeAtoms


