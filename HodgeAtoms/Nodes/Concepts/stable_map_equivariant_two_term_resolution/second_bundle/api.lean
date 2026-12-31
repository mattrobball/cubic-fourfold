module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.second_bundle
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.second_bundle
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system

public section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

variable {B : Scheme.{0}} {Y : Over B} {H : InvertibleSheaf Y.left}
  {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B),
    letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
    HodgeAtoms.IsVeryAmple K (Limits.pullback Y.hom s)
      ((InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : StableMapPolarizationData Y H hH n d hd)

/-- The second bundle of a marked map is the direct sum of the direct image of a power of a power
of the graph line bundle and of the restrictions of the power to the markings. -/
theorem nonempty_secondBundle_iso (s r : ℕ) {T : Over B} (x : MarkedMapObject Y.hom T.hom n)
    {G : InvertibleSheaf x.of.obj.curve.total}
    (hG : (pol.sheaf T x).tensorProduct
      ((InvertibleSheaf.pullback (x.of.obj.map ≫ pullback.fst _ _)).obj H) = G) :
    Nonempty ((secondBundle pol s r).obj T x ≅ (⨁ fun o : Option (Fin n) => o.elim
      ((pushforward x.of.obj.curve.toBase).obj (TauCeti.tensorPow (TauCeti.tensorPow G s) r).obj)
      (fun i => (Scheme.Modules.pullback (x.of.obj.curve.marking i)).obj
        (TauCeti.tensorPow G s).obj) : T.left.Modules)) := by
  subst hG
  exact ⟨MarkedModuleSystem.directSumIso _ T x ≪≫ biproduct.mapIso fun o => match o with
    | none => ((((graphLineSystem pol).power s).power r).directImageIso T x).symm
    | some i => (((graphLineSystem pol).power s).evaluationIso i T x).symm⟩

/-- Base change of the second bundle along a cartesian map to a stable map of degree `d` is an
isomorphism. -/
theorem isIso_secondBundle_map (s r : ℕ) {S T : Over B} {a : S ⟶ T}
    {y : MarkedMapObject Y.hom S.hom n} {x : MarkedMapObject Y.hom T.hom n}
    (c : MarkedCartesianMap a y x) (hs : PrestableMap.IsStableMap x.of.obj)
    (hx : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.left),
      HilbertGraph.fiberEulerDegree x.of.obj.curve.toBase
        (x.of.obj.map ≫ pullback.fst _ _) H K s = (d : ℤ)) :
    IsIso ((secondBundle pol s r).map c) :=
  MarkedModuleSystem.isIso_directSum_map _ c (by
    rintro (_ | i)
    · exact MarkedLineSystem.isIso_directImage_map _ c
        (isFiberGenerated_graphLineSystem_power_power pol s r x hs hx)
    · exact MarkedLineSystem.isIso_evaluation_map _ i c)

end HodgeAtoms.Stack
