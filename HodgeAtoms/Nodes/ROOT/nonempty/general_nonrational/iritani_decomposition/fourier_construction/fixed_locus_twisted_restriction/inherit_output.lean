module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.output_atlas
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.reindex_perm
import Mathlib.Logic.Equiv.Fin.Basic
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option backward.isDefEq.respectTransparency false
open Stack


/-- The output incidence and stationarity tests pass to the output
branch when the last two marks are interchanged after cutting. -/
theorem bigJFixed_inherit_output (Y F₀ : SmoothProjectiveComplexVariety)
    (i₀ : F₀.over ⟶ Y.over) [ModObj (T').X Y.over] {m₀ l k : ℕ}
    (ξ : MarkedMapObject Y.over.hom (𝟙 S) (m₀+1))
    (P : MarkedMapObject Y.over.hom (𝟙 S) (l+1+1))
    (Q : MarkedMapObject Y.over.hom (𝟙 S) (k+1))
    {e : OneNodeMarks (Fin.last (l+1)) (Fin.last k) ≃ Fin (m₀+1)}
    (out : e (.inl (finSuccAboveEquiv (Fin.last _) (Fin.last l))) = Fin.last m₀) :
    let W := Over.mk (𝟙 S)
    let geo := fun {j} (M : MarkedMapObject Y.over.hom (𝟙 S) j) =>
      (⟨W,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.over.hom j))
    ∀ c : OneNodeGlued (Fin.last _) (Fin.last _) e (geo P) (geo Q) (geo ξ),
      c.baseLeft = Iso.refl W →
    let test := fun {m₀} (ξ : MarkedMapObject Y.over.hom (𝟙 S) (m₀+1)) =>
      (∃ q : ComplexPoint F₀.over, ξ.of.obj.curve.marking (Fin.last m₀) ≫
        ξ.of.obj.map ≫ pullback.fst _ _ = (Point.map i₀ q).left) ∧
      (∀ (Q' : Over S) [IsIntegral Q'.left] [UniversallyOpen Q'.hom]
        (j : Q'.left ⟶ ξ.of.obj.curve.total) (_ : j ≫ ξ.of.obj.curve.toBase = Q'.hom)
        (_ : ξ.of.obj.curve.marking (Fin.last m₀) (IsLocalRing.closedPoint ℂ) ∈ Set.range j)
        (f : Q' ⟶ Y.over), j ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left →
        f ∈ (fixedPointFunctor (T').X Y.over).obj (op Q'))

    let τ := Equiv.swap (Fin.last l).castSucc (Fin.last (l+1))
    test ξ → test (m₀ := l+1) ⟨⟨P.of.obj.reindex τ.toEmbedding,P.of.property⟩⟩ := by
  intro W geo c cl test τ h
  obtain ⟨hit,germ⟩ := h
  let X : MarkedMapObject Y.over.hom (𝟙 S) (l+1+1) :=
    ⟨⟨P.of.obj.reindex τ.toEmbedding,P.of.property⟩⟩
  have left : c.left ≫ ξ.of.obj.curve.toBase = X.of.obj.curve.toBase := by
    have h := c.left_base
    rw [cl] at h
    exact h.trans (Category.comp_id _)
  have map : c.left ≫ ξ.of.obj.map ≫ pullback.fst _ _ = X.of.obj.map ≫ pullback.fst _ _ :=
    c.left_map
  have mark : X.of.obj.curve.marking (Fin.last (l+1)) ≫ c.left =
      ξ.of.obj.curve.marking (Fin.last m₀) := by
    have h := c.left_mark (finSuccAboveEquiv (Fin.last _) (Fin.last l))
    rw [cl,out] at h
    change P.of.obj.curve.marking
      (τ (Fin.last (l+1))) ≫ c.left = _
    rw [Equiv.swap_apply_right]
    rw [← Fin.succAbove_last]
    exact h.trans (Category.id_comp _)
  change test X
  constructor
  · obtain ⟨y,hy⟩ := hit
    refine ⟨y,?_⟩
    change X.of.obj.curve.marking _ ≫ X.of.obj.map ≫ _ = _
    rw [← map,← Category.assoc,mark,hy]
  · intro T₀ _ _ j hj hm f hf
    refine germ T₀ (j ≫ c.left) (by rw [Category.assoc,left]; exact hj) ?_ f ?_
    · obtain ⟨y,hy⟩ := hm
      exact ⟨y,by rw [Scheme.Hom.comp_apply,hy,← Scheme.Hom.comp_apply,mark]⟩
    · rw [Category.assoc,map]
      exact hf
end HodgeAtoms
