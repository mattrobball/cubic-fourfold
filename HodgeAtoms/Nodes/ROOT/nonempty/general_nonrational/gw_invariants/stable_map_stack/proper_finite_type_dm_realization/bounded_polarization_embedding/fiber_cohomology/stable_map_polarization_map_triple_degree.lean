module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_map_polarization_euler_degree_tensor_add

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The Euler degree of the triple pullback of a target line bundle is three times the
prestable-map degree. -/
@[blueprint "stable_map_polarization_map_triple_degree"]
theorem stableMapPolarization_mapTripleDegree
    (K : Type u) [Field K] (n : ℕ) {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))]
    (P : PointedPrestableFamily (Spec (.of K)) n)
    (f : P.total ⟶ Y)
    (hf : f ≫ (Y ↘ Spec (.of K)) = P.toBase)
    (H : InvertibleSheaf Y) :
    InvertibleSheaf.eulerDegree K
      ((InvertibleSheaf.pullback f).obj ((H.tensorProduct H).tensorProduct H)) =
      3 * PrestableMap.degree K ⟨P, f, hf⟩ (LineBundleClass.mk H) := by
  have eOuter : (InvertibleSheaf.pullback f).obj ((H.tensorProduct H).tensorProduct H) ≅
      InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback f).obj (H.tensorProduct H))
        ((InvertibleSheaf.pullback f).obj H) :=
    InvertibleSheaf.pullbackTensorProductIso f (H.tensorProduct H) H
  have eInner : (InvertibleSheaf.pullback f).obj (H.tensorProduct H) ≅
      InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback f).obj H)
        ((InvertibleSheaf.pullback f).obj H) :=
    InvertibleSheaf.pullbackTensorProductIso f H H
  have eTot : (InvertibleSheaf.pullback f).obj ((H.tensorProduct H).tensorProduct H) ≅
      InvertibleSheaf.tensorProduct
        (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback f).obj H)
          ((InvertibleSheaf.pullback f).obj H))
        ((InvertibleSheaf.pullback f).obj H) :=
    eOuter ≪≫ InvertibleSheaf.tensorProductCongrLeft eInner
  have eObj : ((InvertibleSheaf.pullback f).obj
        ((H.tensorProduct H).tensorProduct H)).obj ≅
      (InvertibleSheaf.tensorProduct
        (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback f).obj H)
          ((InvertibleSheaf.pullback f).obj H))
        ((InvertibleSheaf.pullback f).obj H)).obj :=
    (ObjectProperty.ι _).mapIso eTot
  have hCongr := InvertibleSheaf.eulerDegree_congr K eObj
  have hAdd1 := stableMapPolarization_eulerDegree_tensorAdd K n P
    (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback f).obj H)
      ((InvertibleSheaf.pullback f).obj H))
    ((InvertibleSheaf.pullback f).obj H)
  have hAdd2 := stableMapPolarization_eulerDegree_tensorAdd K n P
    ((InvertibleSheaf.pullback f).obj H) ((InvertibleSheaf.pullback f).obj H)
  have hDeg : PrestableMap.degree K ⟨P, f, hf⟩ (LineBundleClass.mk H) =
      InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback f).obj H) := by
    rw [PrestableMap.degree_def, LineBundleClass.pullback_mk,
      LineBundleClass.eulerDegree_mk]
  rw [hCongr, hAdd1, hAdd2, hDeg]
  ring

end HodgeAtoms
