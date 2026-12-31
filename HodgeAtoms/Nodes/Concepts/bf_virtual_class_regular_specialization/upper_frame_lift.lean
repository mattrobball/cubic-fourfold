module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_assembly
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_factor
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_dm
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frame.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_chart_eval

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open Pseudofunctor.CoGrothendieck (map)
open scoped TensorProduct AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

set_option backward.isDefEq.respectTransparency false in
/-- The split frames transported to an affine upper chart have the
local lifting property for the pulled obstruction theory. -/
theorem regularSpecialization_upperFrameLift
    {K : Type} [Field K]
    {X X' Base Base' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension Base b) (hB' : SmoothAlgebraicStackOfDimension Base' b')
    (p : StackOver.Hom X Base) (p' : StackOver.Hom X' Base')
    (bmap : StackOver.Hom X' X) (j : StackOver.Hom Base' Base)
    (cell : (bmap.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ Base.X.toSchPseudofunctor) ≅ p'.left ≫ j.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hr : E.HasRanks r₁ r₀) (basecart : IsObstructionBaseChangeSquare p p' bmap j cell)
    (cot : RelativeDmCotangentPresentation p'.left)
    (N N₀ : StackFiniteLocallyFreeModule X.X) (g : N₀.carrier ⟶ N.carrier)
    (Q : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale N₀) ≅ Q.zero.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale N) ≅ Q.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap g) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre Q.differential).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor))))
    (rank : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = r₁)
    (C : RelativeConeEmbeddingChart p'.left) [IsAffine C.U] :
      let split := fun (X : StackInGroupoids.{0}) (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (Y : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) =>
        let R := structureSheafCommRing X.toSchPseudofunctor
        ∃ (k : ℕ)
          (ι : Fin k → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ Y.over Z))
          (π : Fin k → (Y.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z))),
          ∑ i, π i ≫ ι i = 𝟙 _
      let Good := fun (W : RelativeConeEmbeddingChart p.left) (n : ℕ)
        (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
        (s : Fin n → N.carrier.val.obj (op W.point)) =>
        IsConormalFrame hX.1 hB.1 E.presentation Q.differential (Q.iso.hom ≫ E.morphism) N b₁ W w s ∧
        IsAffine W.U ∧ IsAffine W.P ∧
        split X.X (normalSheafChartEtaleObject W).object Q.zero
      let Upper := fun (C : RelativeConeEmbeddingChart p'.left) (n : ℕ)
        (v : letI := C.isClosedImmersion; Fin n → Γ(C.i.conormal.obj, ⊤))
        (u : Fin n → (stackFiniteLocallyFree_pullback bmap.left N).carrier.val.obj (op C.point)) =>
        ∃ (W : RelativeConeEmbeddingChart p.left)
          (sq : RelativeChartSquare (g := bmap.left) (i := j.left) cell W C (fun _ => True))
          (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
          (s : Fin n → N.carrier.val.obj (op W.point)),
          Good W n w s ∧ v = (fun k => sq.conormalSection (w k)) ∧
            u = (fun k => N.carrier.val.map sq.pointMap.op (s k))
      (∀ x : X'.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
        ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
          ∃ C n v u, Upper C n v u ∧ Nonempty (restrictPoint x f ⟶ C.point)) →
    ∀ (n : ℕ) (w : letI := C.isClosedImmersion; Fin n → Γ(C.i.conormal.obj, ⊤))
      (s : Fin n → (stackFiniteLocallyFree_pullback bmap.left N).carrier.val.obj (op C.point)),
      Upper C n w s →
      ∀ (x : X'.X.toSchPseudofunctor.CoGrothendieck)
        (m : (stackFiniteLocallyFree_pullback bmap.left N).carrier.val.obj (op x)) (φ : x ⟶ C.point),
        conePointSieve (stackFiniteLocallyFree_pullbackMap bmap.left g) Upper x m ∈ Scheme.fppfTopology x.base →
        ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
          ConePointEquationAt C w (stackFiniteLocallyFree_pullbackMap bmap.left g) s (restrictPointMap x f ≫ φ)
            ((stackFiniteLocallyFree_pullback bmap.left N).carrier.val.map (restrictPointMap x f).op m) := by
  intro split Good Upper cover n w s hw
  have frame : ∀ C n v u, Upper C n v u → IsPulledConormalFrame bmap.left j.left cell
      hX.1 hX'.1 hB.1 hB'.1 E.presentation cot Q E.morphism N b₁ C v u := by
    rintro C n v u ⟨W, sq, w, s, hw, rfl, rfl⟩
    exact (isPulledConormalFrame_iff bmap.left j.left cell hX.1 hX'.1 hB.1 hB'.1 E.presentation cot
      Q E.morphism N b₁ C _ _).mpr
        (IsConormalFrame.map_square (X := X.X) (X' := X'.X) (S := Base.X) (S' := Base'.X) (e := cell) hX.1 hX'.1 hB.1 hB'.1 E.presentation cot
          Q E.morphism N b₁ sq w s hw.1)
  have hY := regularSpecialization_chartDM hX' C.toSource C.etale
  exact regularSpecialization_pulledLift hX hX' hB hB' p p' bmap j cell E hr basecart cot
    N N₀ g Q b₀ b₁ hb rank Upper frame cover C n w s hw hY
end HodgeAtoms.Stack
