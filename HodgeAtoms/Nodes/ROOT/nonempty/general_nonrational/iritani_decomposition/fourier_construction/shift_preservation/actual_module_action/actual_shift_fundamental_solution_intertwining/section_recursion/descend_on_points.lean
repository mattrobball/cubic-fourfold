module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.detect_on_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_cotangent_transition.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.descend_comparison

public section
open AlgebraicGeometry CategoryTheory MonoidalCategory Scheme.Modules
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Express the comparison in quasicoherent descent as the value of a frame. -/
theorem pullModComp_pointedFrameValue {X Y Z : Scheme.{0}} (f : X ⟶ Y) (M N : Y.Modules)
    (e : (pullback f).obj M ≅ (pullback f).obj N)
    (a : Z ⟶ X) (c : Z ⟶ Y) (ha : a ≫ f = c) :
    (Stacks.AlgebraicGeometry.pullModComp a f c ha M).hom ≫
        (Stacks.AlgebraicGeometry.modulePullbackPseudofunctor.map a.op.toLoc).toFunctor.map e.hom ≫
        (Stacks.AlgebraicGeometry.pullModComp a f c ha N).inv =
      (pointedFrameValue e a ha ha).hom := by
  have h := pointedFrameValue_hom e a ha ha
  rw [← Stacks.AlgebraicGeometry.pullModComp_symm_app,
    ← Stacks.AlgebraicGeometry.pullModComp_symm_app] at h
  exact ((Iso.eq_inv_comp (Stacks.AlgebraicGeometry.pullModComp a f c ha M).symm).mpr h).symm

/-- A common frame on a cover gives detection on points after base change. -/
theorem complexPoints_detect_frame (Z : Over S) [IsReduced Z.left] [LocallyOfFiniteType Z.hom]
    {X : Scheme.{0}} (a : Z.left ⟶ X)
    {M N : Z.left.Modules} {T L : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    {J : Type} [Fintype J] (i : J → (L ⟶ T)) (r : J → (T ⟶ L))
    (hs : ∑ j, r j ≫ i j = 𝟙 _)
    (m : M ≅ (pullback a).obj T) (n : N ≅ (pullback a).obj T)
    (f g : M ⟶ N)
    (h : ∀ x : 𝟙_ (Over S) ⟶ Z, (pullback x.left).map f = (pullback x.left).map g) : f = g := by
  apply (cancel_epi m.inv).mp
  apply (cancel_mono n.hom).mp
  have he : ∑ j, (pullback a).map (r j) ≫ (pullback a).map (i j) = 𝟙 _ := by
    simpa only [Functor.map_sum, Functor.map_comp, CategoryTheory.Functor.map_id] using
      congrArg (pullback a).map hs
  apply complexPoints_detect_sums Z ((pullback a).obj L) (fun j => (pullback a).map (i j))
    (fun j => (pullback a).map (r j)) he (fun j => (pullback a).map (r j))
    (fun j => (pullback a).map (i j)) he
  intro x
  simp only [Functor.map_comp, h]

/-- Descend a comparison of two trivialized sheaves by checking the
comparison on pairs of complex points in the same fibre. -/
theorem descentOfPointwiseFrame {X Y : Over S} (f : X ⟶ Y)
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    [IsReduced (Limits.pullback f.left f.left)]
    [LocallyOfFiniteType (Limits.pullback.fst f.left f.left ≫ X.hom)]
    (M N : Y.left.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
    (e : (pullback f.left).obj M ≅ (pullback f.left).obj N)
    (L : X.left.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.left L]
    {J : Type} [Fintype J] (i : J → (L ⟶ (pullback f.left).obj N))
    (r : J → ((pullback f.left).obj N ⟶ L)) (hs : ∑ j, r j ≫ i j = 𝟙 _)
    (h : ∀ (u v : 𝟙_ (Over S) ⟶ X) (x : S ⟶ Y.left)
      (hu : u.left ≫ f.left = x) (hv : v.left ≫ f.left = x),
      (pointedFrameValue e u.left hu hu).hom = (pointedFrameValue e v.left hv hv).hom) :
    Nonempty (M ≅ N) := by
  apply descentIsoOfPullbackComparison f.left M N e
  intro a b c ha hb
  refine (pullModComp_pointedFrameValue f.left M N e a c ha).trans (Eq.trans ?_
    (pullModComp_pointedFrameValue f.left M N e b c hb).symm)
  let Z : Over S := Over.mk (a ≫ X.hom)
  have : IsReduced Z.left := inferInstanceAs (IsReduced (Limits.pullback f.left f.left))
  have : LocallyOfFiniteType Z.hom := inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst f.left f.left ≫ X.hom))
  let m := ((pullbackComp a f.left ≪≫ pullbackCongr ha).app M).symm ≪≫ (pullback a).mapIso e
  let n := ((pullbackComp a f.left ≪≫ pullbackCongr ha).app N).symm
  apply complexPoints_detect_frame Z a i r hs m n
  intro t
  let u : 𝟙_ (Over S) ⟶ X := Over.homMk (t.left ≫ a) (by rw [Category.assoc]; exact t.w)
  have hab : b ≫ X.hom = a ≫ X.hom := by
    rw [← f.w, ← Category.assoc, hb, ← Category.assoc, ha]
  let v : 𝟙_ (Over S) ⟶ X := Over.homMk (t.left ≫ b) (by rw [Category.assoc, hab]; exact t.w)
  have hu : u.left ≫ f.left = t.left ≫ c := (Category.assoc _ _ _).trans (by rw [ha])
  have hv : v.left ≫ f.left = t.left ≫ c := (Category.assoc _ _ _).trans (by rw [hb])
  apply (cancel_mono ((pullbackComp t.left c ≪≫ pullbackCongr rfl).app N).hom).mp
  rw [pointedFrameValue_restrict e a ha ha t.left u.left rfl rfl rfl hu hu,
    pointedFrameValue_restrict e b hb hb t.left v.left rfl rfl rfl hv hv, h u v _ hu hv]

end HodgeAtoms
