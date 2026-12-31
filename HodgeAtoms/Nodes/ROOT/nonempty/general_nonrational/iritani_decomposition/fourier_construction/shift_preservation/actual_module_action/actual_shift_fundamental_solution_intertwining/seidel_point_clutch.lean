module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_stable_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_clutch_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.smoothing_target.fibre_degree
public noncomputable section
open AlgebraicTopology.Singular


open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj BigOperators TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Pt" => Spec (CommRingCat.of ℂ)


local notation "pt₀" => Over.mk (𝟙 Pt)
local notation "H₂[" Y "]" => IntegralSingularHomology 2 (ComplexPoint (Y).over)
local notation "evAt[" Y ", " f ", " j "]" =>
  (f).toStableMap.obj.of.obj.ev (j) ≫ Limits.pullback.fst (Y).structureMap (𝟙 Pt)

/-- Let Y and Z be smooth projective complex varieties with a morphism u from Y to Z injective on complex points. Given genus-zero stable maps to Z and Y over the complex point with a marking on each whose evaluations agree after u, there is a genus-zero stable map to Z of class the first class plus the pushforward of the second. Every other marking of the first map has its evaluation realized at a marking of the resulting map. -/
@[blueprint "HodgeAtoms.seidelPointClutch"]
theorem seidelPointClutch (Z Y : SmoothProjectiveComplexVariety)
    (u : Y.over ⟶ Z.over) (_hu : Function.Injective (Point.map u))
    (s : H₂[Z]) (c : H₂[Y]) (n m : ℕ) :
    letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
    ∀ (f : Stack.GenusZeroStableMap Z.over n s pt₀)
      (t : Stack.GenusZeroStableMap Y.over m c pt₀) (a : Fin n) (b : Fin m),
      evAt[Z,f,a] = evAt[Y,t,b] ≫ u.left →
      ∃ (l : ℕ) (p : Stack.GenusZeroStableMap Z.over l
          (s + IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap u)) c) pt₀),
        ∀ j : Fin n, j ≠ a → ∃ i : Fin l, evAt[Z,p,i] = evAt[Z,f,j] := by
  let : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
  intro f t a b he
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
  cases m with
  | zero => exact Fin.elim0 b
  | succ m =>
  let σ := Equiv.swap (Fin.last n) a
  let τ := Equiv.swap (Fin.last m) b
  let θ := Limits.pullback.lift
    (Limits.pullback.fst Y.structureMap (𝟙 Pt) ≫ u.left)
    (Limits.pullback.snd Y.structureMap (𝟙 Pt))
    (show (_ ≫ u.left) ≫ Z.structureMap = _ ≫ 𝟙 Pt by
      rw [Category.assoc, show u.left ≫ Z.structureMap = Y.structureMap from Over.w u,
        Limits.pullback.condition])
  have hθ : θ ≫ Limits.pullback.snd Z.structureMap (𝟙 Pt) =
      Limits.pullback.snd Y.structureMap (𝟙 Pt) := Limits.pullback.lift_snd _ _ _
  have hfst : θ ≫ Limits.pullback.fst Z.structureMap (𝟙 Pt) =
      Limits.pullback.fst Y.structureMap (𝟙 Pt) ≫ u.left := Limits.pullback.lift_fst _ _ _
  let f₀ := f.toStableMap.obj
  let t₀ := t.toStableMap.obj
  let t₁ : Stack.MarkedMapObject Z.structureMap (𝟙 Pt) (m+1) :=
    ⟨⟨t₀.of.obj.postcomp θ hθ, t₀.of.property⟩⟩
  let F : Stack.MarkedMapObject Z.structureMap (𝟙 Pt) (n+1) :=
    ⟨⟨f₀.of.obj.reindex σ.toEmbedding, f₀.of.property⟩⟩
  let G : Stack.MarkedMapObject Z.structureMap (𝟙 Pt) (m+1) :=
    ⟨⟨t₁.of.obj.reindex τ.toEmbedding, t₁.of.property⟩⟩
  have hf (j : Fin (n+1)) : F.of.obj.ev j = f₀.of.obj.ev (σ j) :=
    f₀.of.obj.reindex_ev σ.toEmbedding j
  have ht (j : Fin (m+1)) : G.of.obj.ev j = t₀.of.obj.ev (τ j) ≫ θ :=
    (t₁.of.obj.reindex_ev τ.toEmbedding j).trans (t₀.of.obj.postcomp_ev θ hθ _)
  have h : F.of.obj.ev (Fin.last n) = G.of.obj.ev (Fin.last m) := by
    apply (cancel_mono (Limits.pullback.fst Z.structureMap (𝟙 Pt))).mp
    rw [hf, ht, show σ (Fin.last n) = a from Equiv.swap_apply_left _ _,
      show τ (Fin.last m) = b from Equiv.swap_apply_left _ _, Category.assoc, hfst]
    exact he.trans (Category.assoc _ _ _)
  obtain ⟨hz, hev⟩ := seidelClutchMap _ _ F.of.property G.of.property h
  have hdf : markedMapFibreDegree Z.scheme Z.structureMap (n+1) F = s :=
    (seidelReindexDegree Z.over f₀ σ.toEmbedding).trans
      ((seidelPointDegree Z.over f₀ s).mp f.fiber_class)
  have hdt : markedMapFibreDegree Y.scheme Y.structureMap (m+1) t₀ = c :=
    (seidelPointDegree Y.over t₀ c).mp t.fiber_class
  have hdg : markedMapFibreDegree Z.scheme Z.structureMap (m+1) G =
      IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap u)) c := by
    refine (seidelReindexDegree Z.over t₁ τ.toEmbedding).trans ?_
    refine (markedMapFibreDegree_postcomp_hom Y.structureMap Z.structureMap u.left
      (Over.w u) θ hθ hfst (m+1) t₀).trans ?_
    rw [hdt]
    rfl
  obtain ⟨r, p, hp⟩ := seidelStableExtension Z.over
    (prestableMapGluing F.of.obj G.of.obj h) hz _
    ((seidelClutchDegree Z.over F G h).trans (congrArg₂ (· + ·) hdf hdg))
  refine ⟨_, p, fun j hj => ?_⟩
  obtain ⟨i, hi⟩ := Fin.eq_castSucc_of_ne_last
    (show σ.symm j ≠ Fin.last n from fun e =>
      hj ((σ.apply_symm_apply j).symm.trans
        ((congrArg σ e).trans (Equiv.swap_apply_left _ _))))
  refine ⟨Fin.castAdd r (Fin.castAdd m i), ?_⟩
  rw [hp, hev, hf, hi, σ.apply_symm_apply]

end HodgeAtoms
