module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frame
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frame.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.exists_through
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_square
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation.api

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

open TauCeti.Stack (twoFiberProduct)

theorem exists_pulledConormalFrame_cover
    (lift : IsRepresentableWith (HoldsViaSome @Etale)
      (twoFiberProduct.lift.{1, 0} p i g p' e))
    {prop : MorphismProperty Scheme.{0}}
    (baseFlat : IsRepresentableWith (HoldsViaSome prop) i)
    (stable : ∀ {Y Z T : Scheme.{0}} (a : Y ⟶ Z) (b : Z ⟶ T), Etale a → prop b → prop (a ≫ b))
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (A : RelativeDmCotangentPresentation p) (A' : RelativeDmCotangentPresentation p')
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (m : K ⟶ A.cotangentObject hX hS)
    (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.neg.dual)
    (Good : ∀ (c : RelativeConeEmbeddingChart p) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → N.carrier.val.obj (op c.point)), Prop)
    (frame : ∀ c n w s, Good c n w s →
      IsConormalFrame hX hS A P.differential (P.iso.hom ≫ m) N dualIso c w s)
    (Upper : ∀ (c : RelativeConeEmbeddingChart p') (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
      (_ : Fin n → (stackFiniteLocallyFree_pullback g N).carrier.val.obj (op c.point)), Prop)
    (hu : ∀ (W : RelativeConeEmbeddingChart p) (W' : RelativeConeEmbeddingChart p')
      (sq : RelativeChartSquare (g := g) (i := i) e W W' (fun r => prop r)) (n : ℕ)
      (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
      (s : Fin n → N.carrier.val.obj (op W.point)),
      Good W n w s →
      IsPulledConormalFrame g i e hX hX' hS hS' A A' P m N dualIso W'
        (fun k => sq.conormalSection (w k)) (fun k => N.carrier.val.map sq.pointMap.op (s k)) →
      Upper W' n (fun k => sq.conormalSection (w k)) (fun k => N.carrier.val.map sq.pointMap.op (s k)))
    (hGood : ∀ x : X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
      ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
    (x : X'.toSchPseudofunctor.CoGrothendieck) :
    ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
      ∃ c n w s, Upper c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point) := by
  let S : Sieve x.base :=
    { arrows := fun T f => ∃ c n w s, Upper c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point)
      downward_closed := by
        rintro T T' f ⟨c, n, w, s, hG, ⟨φ⟩⟩ h'
        obtain ⟨σ, -⟩ := exists_restrictPoint_lift (restrictPointMap x (h' ≫ f)) f h' rfl
        exact ⟨c, n, w, s, hG, ⟨σ ≫ φ⟩⟩ }
  refine ⟨S, ?_, fun T f hf => hf⟩
  obtain ⟨R, hR, hR1⟩ := hGood ((Pseudofunctor.CoGrothendieck.map g).obj x)
  refine GrothendieckTopology.transitive _ hR _ ?_
  intro T f hf
  obtain ⟨W, n, w, s, hG, ⟨φ⟩⟩ := hR1 f hf
  obtain ⟨θ, hθ⟩ := exists_restrictPoint_lift (x := (Pseudofunctor.CoGrothendieck.map g).obj x)
    ((Pseudofunctor.CoGrothendieck.map g).map (restrictPointMap x f)) f (𝟙 T) (Category.id_comp f)
  obtain ⟨R', hR', hsq⟩ := exists_chartSquare_point_of_property lift baseFlat stable W (restrictPoint x f) (θ ≫ φ)
  refine GrothendieckTopology.superset_covering _ ?_ hR'
  intro T' f' hf'
  obtain ⟨W', sq, φ', -⟩ := hsq f' hf'
  obtain ⟨σ, -⟩ := exists_restrictPoint_section (restrictPointMap (restrictPoint x f) f' ≫ restrictPointMap x f)
  refine ⟨W', n, _, _, hu W W' sq n w s hG ?_, ⟨σ ≫ φ'⟩⟩
  exact (isPulledConormalFrame_iff g i e hX hX' hS hS' A A' P m N dualIso W' _ _).mpr
    (IsConormalFrame.map_square hX hX' hS hS' A A' P m N dualIso sq w s (frame W n w s hG))

end HodgeAtoms.Stack
