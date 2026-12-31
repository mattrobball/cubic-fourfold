module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

universe u

/-- The forward direction of `exists_opens_fiber_trivial_iff`. Let `U` be the union of the opens
`V` of the base over which `L` becomes trivial on `X ×_S V`. For every field `K` and every
morphism `t : Spec K ⟶ S` whose image lies in `U`, the pullback of `L` to `X ×_S Spec K` is
trivial. -/
theorem exists_opens_fiber_trivial_forward {S X : Scheme.{u}} (π : X ⟶ S)
    (L : InvertibleSheaf X) :
    ∃ U : S.Opens,
      (∀ V : S.Opens,
        Nonempty ((InvertibleSheaf.pullback (pullback.fst π V.ι)).obj L ≅
          InvertibleSheaf.trivial (pullback π V.ι)) →
        V ≤ U) ∧
      ∀ (K : Type u) [Field K] (t : Spec (.of K) ⟶ S),
        (∀ x : Spec (.of K), t x ∈ U) →
          Nonempty ((InvertibleSheaf.pullback (pullback.fst π t)).obj L ≅
            InvertibleSheaf.trivial (pullback π t)) := by
  let P : S.Opens → Prop := fun V =>
    Nonempty ((InvertibleSheaf.pullback (pullback.fst π V.ι)).obj L ≅
      InvertibleSheaf.trivial (pullback π V.ι))
  let U : S.Opens := iSup (fun V : {V : S.Opens // P V} => V.1)
  have hUle : ∀ V : S.Opens, P V → V ≤ U := fun V hV =>
    le_iSup (fun W : {W : S.Opens // P W} => W.1) ⟨V, hV⟩
  refine ⟨U, hUle, fun K _ t ht => ?_⟩
  classical
  let x₀ : Spec (.of K) := default
  have hx₀ : t x₀ ∈ U := ht x₀
  obtain ⟨⟨V, hV⟩, hxV⟩ := TopologicalSpace.Opens.mem_iSup.mp hx₀
  obtain ⟨e⟩ := hV
  have hrange : Set.range t ⊆ Set.range V.ι := by
    rintro y ⟨x, rfl⟩
    rw [Subsingleton.elim x x₀]
    have hxV' : t x₀ ∈ (V : Set S) := hxV
    rw [← Scheme.Opens.range_ι V] at hxV'
    exact hxV'
  let t' : Spec (.of K) ⟶ V := IsOpenImmersion.lift V.ι t hrange
  have hlift : t' ≫ V.ι = t := IsOpenImmersion.lift_fac V.ι t hrange
  let u : pullback π t ⟶ pullback π V.ι :=
    pullback.lift (pullback.fst π t) (pullback.snd π t ≫ t')
      (by rw [Category.assoc, hlift, ← pullback.condition])
  have hu : u ≫ pullback.fst π V.ι = pullback.fst π t := pullback.lift_fst _ _ _
  have htriv : ∀ {X' Y' : Scheme.{u}} (φ : X' ⟶ Y'),
      (InvertibleSheaf.pullback φ).obj (InvertibleSheaf.trivial Y') ≅
        InvertibleSheaf.trivial X' :=
    fun φ => ObjectProperty.isoMk _ (eqToIso (InvertibleSheaf.pullback_obj_obj φ _) ≪≫
      InvertibleSheaf.pullbackTrivialObjIso φ)
  exact ⟨eqToIso (congrArg (fun f => (InvertibleSheaf.pullback f).obj L) hu).symm ≪≫
    ((InvertibleSheaf.pullbackComp u (pullback.fst π V.ι)).app L).symm ≪≫
    (InvertibleSheaf.pullback u).mapIso e ≪≫ htriv u⟩

end HodgeAtoms.HilbertGraph
