module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.module_system_frames
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.system_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_polarization_degree_object_property
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system.api
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback

public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)
namespace HodgeAtoms.Stack
universe u

variable {B : Scheme.{0}} {Y : Over B} {H : InvertibleSheaf Y.left}
  {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B),
    letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
    HodgeAtoms.IsVeryAmple K (Limits.pullback Y.hom s)
      ((InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : StableMapPolarizationData Y H hH n d hd)

/-- On stable maps of degree `d` the polarization is fibrewise generated of degree
`3 d + n - 2`. -/
theorem isFiberGenerated_ofPolarization {T : Over B}
    (x : MarkedMapObject Y.hom T.hom n) (hs : PrestableMap.IsStableMap x.of.obj)
    (hx : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.left),
      HilbertGraph.fiberEulerDegree x.of.obj.curve.toBase
        (x.of.obj.map ≫ pullback.fst _ _) H K s = (d : ℤ)) :
    IsFiberGenerated x.of.obj.curve
      ((MarkedLineSystem.ofPolarization pol).sheaf T x) (3 * d + n - 2) := by
  rw [MarkedLineSystem.ofPolarization_sheaf]
  refine (isFiberGenerated_iff _ _ _).mpr fun K _ _ s => ?_
  let : (pullback x.of.obj.curve.toBase s).Over (Spec (.of K)) :=
    ⟨pullback.snd x.of.obj.curve.toBase s⟩
  obtain ⟨-, hva, hdeg⟩ := pol.fiber_veryAmple_and_degree T x hs
    (fun K _ _ s => hx K s) K s
  exact ⟨isGloballyGenerated_of_isVeryAmple hva, hdeg⟩

include hH in
/-- On stable maps of degree `d` the pullback of the hyperplane bundle is fibrewise generated of
degree `d`. -/
theorem isFiberGenerated_ofTarget {T : Over B}
    (x : MarkedMapObject Y.hom T.hom n)
    (hx : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.left),
      HilbertGraph.fiberEulerDegree x.of.obj.curve.toBase
        (x.of.obj.map ≫ pullback.fst _ _) H K s = (d : ℤ)) :
    IsFiberGenerated x.of.obj.curve
      ((MarkedLineSystem.ofTarget H).sheaf T x) d := by
  rw [MarkedLineSystem.ofTarget_sheaf]
  refine (isFiberGenerated_iff _ _ _).mpr fun K _ _ s => ?_
  let v := x.of.obj
  let p := pullback.fst v.curve.toBase s
  let : (pullback v.curve.toBase s).Over (Spec (.of K)) := ⟨pullback.snd v.curve.toBase s⟩
  let s' : Spec (.of K) ⟶ B := s ≫ T.hom
  let : (pullback Y.hom s').Over (Spec (.of K)) := ⟨pullback.snd Y.hom s'⟩
  let q : pullback v.curve.toBase s ⟶ pullback Y.hom s' :=
    pullback.lift (p ≫ v.map ≫ pullback.fst _ _) (pullback.snd v.curve.toBase s) (by
      have h1 : v.map ≫ pullback.fst Y.hom T.hom ≫ Y.hom = v.curve.toBase ≫ T.hom := by
        rw [pullback.condition, ← Category.assoc, v.w]
      rw [Category.assoc, Category.assoc, h1, ← Category.assoc, pullback.condition,
        Category.assoc])
  have hq : q ≫ pullback.fst Y.hom s' = p ≫ v.map ≫ pullback.fst _ _ := pullback.lift_fst _ _ _
  have i₁ := (ObjectProperty.ι _).mapIso
    ((InvertibleSheaf.pullbackCompIsoOfEq (f := p) (g := v.map ≫ pullback.fst Y.hom T.hom)
      rfl).app H)
  have i₂ := (ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullbackCompIsoOfEq hq).app H)
  refine ⟨(InvertibleSheaf.isGloballyGenerated_iff_of_iso (i₁ ≪≫ i₂.symm)).mpr
    ((isGloballyGenerated_of_isVeryAmple (hH K s')).pullback q), ?_⟩
  exact (InvertibleSheaf.eulerDegree_congr K i₁).trans (hx K s)

/-- The product of the polarization and the pulled back hyperplane bundle. -/
def graphLineSystem : MarkedLineSystem Y n :=
  (MarkedLineSystem.ofPolarization pol).tensor (MarkedLineSystem.ofTarget H)

/-- On stable maps of degree `d` the graph line bundle is fibrewise generated. -/
theorem isFiberGenerated_graphLineSystem_power (r : ℕ) {T : Over B}
    (x : MarkedMapObject Y.hom T.hom n) (hs : PrestableMap.IsStableMap x.of.obj)
    (hx : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.left),
      HilbertGraph.fiberEulerDegree x.of.obj.curve.toBase
        (x.of.obj.map ≫ pullback.fst _ _) H K s = (d : ℤ)) :
    IsFiberGenerated x.of.obj.curve
      (((graphLineSystem pol).power r).sheaf T x) (r * (3 * d + n - 2 + d)) := by
  rw [MarkedLineSystem.power_sheaf, graphLineSystem, MarkedLineSystem.tensor_sheaf]
  exact ((isFiberGenerated_ofPolarization pol x hs hx).tensorProduct
    (isFiberGenerated_ofTarget (hH := hH) x hx)).tensorPow r

/-- On stable maps of degree `d` a power of a power of the graph line bundle is fibrewise
generated. -/
theorem isFiberGenerated_graphLineSystem_power_power (s r : ℕ) {T : Over B}
    (x : MarkedMapObject Y.hom T.hom n) (hs : PrestableMap.IsStableMap x.of.obj)
    (hx : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.left),
      HilbertGraph.fiberEulerDegree x.of.obj.curve.toBase
        (x.of.obj.map ≫ pullback.fst _ _) H K s = (d : ℤ)) :
    IsFiberGenerated x.of.obj.curve
      ((((graphLineSystem pol).power s).power r).sheaf T x)
      (r * (s * (3 * d + n - 2 + d))) := by
  rw [MarkedLineSystem.power_sheaf]
  exact (isFiberGenerated_graphLineSystem_power pol s x hs hx).tensorPow r

/-- The second bundle with exponents `s` and `r`: for `G` the power `s` of the graph line bundle,
the direct image of the power `r` of `G` together with the values of `G` at the markings. -/
def secondBundle (s r : ℕ) : MarkedModuleSystem Y n :=
  MarkedModuleSystem.directSum fun o : Option (Fin n) =>
    o.elim (((graphLineSystem pol).power s).power r).directImage
      ((graphLineSystem pol).power s).evaluation

/-- The rank of the second bundle. -/
theorem rank_secondBundle (s r : ℕ) {T : Over B}
    (x : MarkedMapObject Y.hom T.hom n) (hs : PrestableMap.IsStableMap x.of.obj)
    (hx : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.left),
      HilbertGraph.fiberEulerDegree x.of.obj.curve.toBase
        (x.of.obj.map ≫ pullback.fst _ _) H K s = (d : ℤ)) :
    IsFiniteLocallyFreeOfRank.{0, 0, 0} ((secondBundle pol s r).obj T x)
      (r * (s * (3 * d + n - 2 + d)) + 1 + n) := by
  have h := MarkedModuleSystem.rank_directSum (fun o : Option (Fin n) =>
    o.elim (((graphLineSystem pol).power s).power r).directImage
      ((graphLineSystem pol).power s).evaluation)
    (fun o => o.elim (r * (s * (3 * d + n - 2 + d)) + 1) fun _ => 1) T x (by
      rintro (_ | i)
      · exact MarkedLineSystem.rank_directImage _ T x
          (isFiberGenerated_graphLineSystem_power_power pol s r x hs hx)
      · exact MarkedLineSystem.rank_evaluation _ i T x)
  have hs : ∑ o : Option (Fin n), o.elim (r * (s * (3 * d + n - 2 + d)) + 1) (fun _ => 1) =
      r * (s * (3 * d + n - 2 + d)) + 1 + n := by simp [Fintype.sum_option]
  rwa [hs] at h

/-- The rank of the direct image of the polarization. -/
theorem rank_directImage_ofPolarization {T : Over B}
    (x : MarkedMapObject Y.hom T.hom n) (hs : PrestableMap.IsStableMap x.of.obj)
    (hx : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.left),
      HilbertGraph.fiberEulerDegree x.of.obj.curve.toBase
        (x.of.obj.map ≫ pullback.fst _ _) H K s = (d : ℤ)) :
    IsFiniteLocallyFreeOfRank.{0, 0, 0}
      ((MarkedLineSystem.ofPolarization pol).directImage.obj T x) (3 * d + n - 1) := by
  have h := MarkedLineSystem.rank_directImage _ T x (isFiberGenerated_ofPolarization pol x hs hx)
  rwa [show 3 * d + n - 2 + 1 = 3 * d + n - 1 by omega] at h

variable [(stableMapPolarizationDegreeProperty Y H n d).IsClosedUnderMapObj]

/-- The direct image of the polarization satisfies base change on stable maps of degree `d`. -/
theorem isBaseChangeOn_directImage_ofPolarization :
    (MarkedLineSystem.ofPolarization pol).directImage.IsBaseChangeOn
      (stableMapPolarizationDegreeProperty Y H n d) :=
  MarkedModuleSystem.isBaseChangeOn_of_isIso _ _ fun _ _ _ X _ c =>
    MarkedLineSystem.isIso_directImage_map _ c (isFiberGenerated_ofPolarization pol X.obj.obj X.obj.property (fun K _ _ s => X.property K s))

/-- The second bundle satisfies base change on stable maps of degree `d`. -/
theorem isBaseChangeOn_secondBundle (s r : ℕ) :
    (secondBundle pol s r).IsBaseChangeOn (stableMapPolarizationDegreeProperty Y H n d) :=
  MarkedModuleSystem.isBaseChangeOn_of_isIso _ _ fun _ _ _ X _ c =>
    MarkedModuleSystem.isIso_directSum_map _ c (by
      rintro (_ | i)
      · exact MarkedLineSystem.isIso_directImage_map _ c
          (isFiberGenerated_graphLineSystem_power_power pol s r X.obj.obj X.obj.property (fun K _ _ s => X.property K s))
      · exact MarkedLineSystem.isIso_evaluation_map _ i c)

/-- Stable maps of degree `d` have local frames of the direct image of the polarization. -/
theorem exists_frame_directImage_ofPolarization (T : Over B)
    (X : (stableMapPolarizationDegreeProperty Y H n d).fullsubcategory.obj ⟨op T⟩) (t : T.left) :
    ∃ V : T.left.Opens, t ∈ V ∧ Nonempty
      (((MarkedLineSystem.ofPolarization pol).directImage.frames
        (isBaseChangeOn_directImage_ofPolarization pol) (ULift.{0} (Fin (3 * d + n - 1)))).Fr
        (Over.mk (V.ι ≫ T.hom))
        (((stableMapPolarizationDegreeProperty Y H n d).fullsubcategory.map
          (Over.homMk V.ι : Over.mk (V.ι ≫ T.hom) ⟶ T).op.toLoc).toFunctor.obj X)) :=
  MarkedModuleSystem.exists_frame_of_free _ _ T X t
    (exists_open_free_of_rank _ _ (rank_directImage_ofPolarization pol X.obj.obj X.obj.property (fun K _ _ s => X.property K s)) t)

/-- Stable maps of degree `d` have local frames of the second bundle. -/
theorem exists_frame_secondBundle (s r : ℕ) (T : Over B)
    (X : (stableMapPolarizationDegreeProperty Y H n d).fullsubcategory.obj ⟨op T⟩) (t : T.left) :
    ∃ V : T.left.Opens, t ∈ V ∧ Nonempty
      (((secondBundle pol s r).frames (isBaseChangeOn_secondBundle pol s r)
        (ULift.{0} (Fin (r * (s * (3 * d + n - 2 + d)) + 1 + n)))).Fr
        (Over.mk (V.ι ≫ T.hom))
        (((stableMapPolarizationDegreeProperty Y H n d).fullsubcategory.map
          (Over.homMk V.ι : Over.mk (V.ι ≫ T.hom) ⟶ T).op.toLoc).toFunctor.obj X)) :=
  MarkedModuleSystem.exists_frame_of_free _ _ T X t
    (exists_open_free_of_rank _ _ (rank_secondBundle pol s r X.obj.obj X.obj.property (fun K _ _ s => X.property K s)) t)

end HodgeAtoms.Stack
