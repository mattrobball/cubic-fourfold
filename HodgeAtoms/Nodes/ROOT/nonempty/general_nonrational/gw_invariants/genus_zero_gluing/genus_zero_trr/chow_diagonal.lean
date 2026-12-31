module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.chow_restrict_gysin
public import StacksFrontier.AlgebraicGeometry.Chow.SmoothIntersectionProduct
import StacksFrontier.AlgebraicGeometry.Chow.Intersection.CohenMacaulayIntersectionProduct
import StacksFrontier.AlgebraicGeometry.Chow.FamilyFibreDivisors.FibreDeltaDimension
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinTransversal

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Chow
open scoped TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- For a smooth test scheme and a smooth inverse image of expected dimension,
the diagonal cap transported to that inverse image is the ordinary Gysin map. -/
@[blueprint "HodgeAtoms.trrChow_diagonal_cap"]
theorem trrChow_diagonal_cap {k : Type} [Field k] {X T W : Scheme}
    (s : X ⟶ (fieldChowSituation k).S) [Smooth s] {N : ℕ}
    (hN : Stacks.AlgebraicGeometry.RelativeDimension s N)
    (g : T ⟶ Limits.pullback s s) [LocallyOfFiniteType g]
    [Smooth (g ≫ selfProductStructure (fieldChowSituation k) s)]
    (sW : W ⟶ (fieldChowSituation k).S) [Smooth sW]
    (u : W ⟶ T) [LocallyOfFiniteType u]
    (hu : u ≫ (g ≫ selfProductStructure (fieldChowSituation k) s) = sW)
    (θ : Limits.pullback (pullback.diagonal s) g ≅ W)
    (hθ : θ.hom ≫ u = pullback.snd (pullback.diagonal s) g)
    (hb : θ.hom ≫ sW = pullback.fst (pullback.diagonal s) g ≫ s) (d e : ℕ)
    (hd : Stacks.AlgebraicGeometry.RelativeDimension sW d)
    (he : Stacks.AlgebraicGeometry.RelativeDimension
      (g ≫ selfProductStructure (fieldChowSituation k) s) e)
    (hp : (N : ℤ) = (e : ℤ) - d)
    (n : ℤ) (z : chowGroup (fieldChowSituation k)
      (g ≫ selfProductStructure (fieldChowSituation k) s) n) :
    chowPushforwardOfIso (fieldChowSituation k) (pullback.fst (pullback.diagonal s) g ≫ s)
      sW θ.hom hb (n - N) ((smoothDiagonalGysinClass (fieldChowSituation k) s hN).cap g n z) =
      smoothGysinChow (fieldChowSituation k) sW _ hu N n z := by
  let C := fieldChowSituation k
  let t := g ≫ selfProductStructure C s
  refine trrChow_restrict_gysin s (selfProductStructure C s) (pullback.diagonal s)
    (diagonal_comp_selfProductStructure C s) g sW u hu θ hθ hb d e hd he N hp
    (smoothDiagonalGysinClass C s hN) ?_ n z
  refine Intersection.diagonalGysinClassOverField_capCohenMacaulayFormula k s hN e g
    (Stacks.WeilCohomology.deltaDimension_irreducibleComponent_of_relativeDimension k t e he)
    ?_ (fun ξ _ => Stacks.WeilCohomology.isCohenMacaulayLocalRing_stalk_of_smooth k t _)
  have hh : pullback.snd (pullback.diagonal s) g ≫ t = θ.hom ≫ sW := by
    rw [← hθ, Category.assoc, show u ≫ t = sW from hu]
  refine (schemeDeltaDimension_congr C hh).trans_le ?_
  rw [schemeDeltaDimension_comp_iso, show (e : ℤ) - N = d by omega]
  exact Stacks.WeilCohomology.schemeDeltaDimension_le_of_relativeDimension sW hd

/-- Over a smooth base the diagonal intersection is the Gysin map from the
ambient product when the matched product is smooth of expected dimension. -/
@[blueprint "HodgeAtoms.trrChow_intersection_gysin"]
theorem trrChow_intersection_gysin {k : Type} [Field k] {X L R : Scheme}
    (s : X ⟶ (fieldChowSituation k).S) [Smooth s] {N : ℕ}
    (hN : Stacks.AlgebraicGeometry.RelativeDimension s N)
    (a : L ⟶ X) [LocallyOfFiniteType a] (b : R ⟶ X) [LocallyOfFiniteType b]
    (i j : ℤ) (x : chowGroup (fieldChowSituation k) (a ≫ s) i)
    (y : chowGroup (fieldChowSituation k) (b ≫ s) j) :
    let C := fieldChowSituation k
    let g := exteriorToSelfProduct C s a b
    let θ := pullbackDiagonalMapIdIso a b s
    let sW := pullback.fst a b ≫ (a ≫ s)
    let t := pullback.fst (a ≫ s) (b ≫ s) ≫ (a ≫ s)
    let hδ := fun x (_ : IsClosed ({x} : Set C.S)) => fieldChowSituation_dimensionFunction k x
    ∀ [Smooth t] [Smooth sW] (u : Limits.pullback a b ⟶ Limits.pullback (a ≫ s) (b ≫ s))
      [LocallyOfFiniteType u] (hu : u ≫ t = sW)
      (_ : θ.hom ≫ u = pullback.snd (pullback.diagonal s) g) (d e : ℕ)
      (_ : Stacks.AlgebraicGeometry.RelativeDimension sW d)
      (_ : Stacks.AlgebraicGeometry.RelativeDimension t e)
      (_ : (N : ℤ) = (e : ℤ) - d),
    smoothIntersectionProductBilin C hδ s hN a b i j x y =
      smoothGysinChow C sW t hu N (i + j)
        (chowExteriorProduct C hδ (a ≫ s) (b ≫ s) i j (x ⊗ₜ[ℤ] y)) := by
  intro C g θ sW t hδ ht hw u hft hu hθ d e hd he hp
  have hg : g ≫ selfProductStructure C s = t := exteriorToSelfProduct_comp_selfProductStructure C s a b
  let : Smooth (g ≫ selfProductStructure C s) := hg.symm ▸ ht
  have hu' : u ≫ (g ≫ selfProductStructure C s) = sW := by rw [hg, hu]
  have he' : Stacks.AlgebraicGeometry.RelativeDimension (g ≫ selfProductStructure C s) e := by
    exact Stacks.WeilCohomology.relativeDimension_congr hg.symm he
  let z := chowExteriorProduct C hδ (a ≫ s) (b ≫ s) i j (x ⊗ₜ[ℤ] y)
  have h := trrChow_diagonal_cap s hN g sW u hu' θ hθ
    (pullbackDiagonalMapIdIso_hom_comp_structure C s a b) d e hd he' hp (i+j)
    (chowGroupCongr C hg.symm (i+j) z)
  refine h.trans ?_
  have conv (t' : Limits.pullback (a ≫ s) (b ≫ s) ⟶ C.S) [Smooth t']
      (h' : t' = t) (hu'' : u ≫ t' = sW) :
      smoothGysinChow C sW t' hu'' N (i + j) (chowGroupCongr C h'.symm (i+j) z) =
      smoothGysinChow C sW t hu N (i + j) z := by
    subst t'
    rfl
  exact conv _ hg hu'

end HodgeAtoms
