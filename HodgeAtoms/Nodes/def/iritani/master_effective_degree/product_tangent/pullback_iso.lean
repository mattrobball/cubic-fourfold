module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangent_determinant
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.pullback_square
import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

universe u

namespace HodgeAtoms

variable (R : Type u) [CommRing R]

/-- An isomorphism over an affine base pulls the tangent determinant back to the tangent
determinant. -/
theorem tangentDeterminant_pullback_isIso {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of R))] [Y.Over (Spec (CommRingCat.of R))] (e : X ⟶ Y) [IsIso e]
    (he : e ≫ (Y ↘ Spec (CommRingCat.of R)) = X ↘ Spec (CommRingCat.of R)) (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (CommRingCat.of R))]
    [SmoothOfRelativeDimension n (Y ↘ Spec (CommRingCat.of R))] :
    Nonempty (tangentDeterminant (R := R) (X := X) n ≅
      (InvertibleSheaf.pullback e).obj (tangentDeterminant (R := R) (X := Y) n)) := by
  haveI : Smooth (X ↘ Spec (CommRingCat.of R)) := SmoothOfRelativeDimension.smooth n _
  haveI : Smooth (Y ↘ Spec (CommRingCat.of R)) := SmoothOfRelativeDimension.smooth n _
  obtain ⟨TX, hTX, hX⟩ := exists_tangentDeterminant_eq R X n
  obtain ⟨TY, hTY, hY⟩ := exists_tangentDeterminant_eq R Y n
  rw [hX, hY]
  have hid : Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 (Spec (CommRingCat.of R)) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  haveI : IsIso (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
    rw [hid]; infer_instance
  have H : IsPullback e (X ↘ Spec (CommRingCat.of R)) (Y ↘ Spec (CommRingCat.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R))) :=
    IsPullback.of_horiz_isIso ⟨by rw [hid, Category.comp_id, he]⟩
  haveI := isIso_relativeDifferentialsPullbackHom H
  let c : (FiniteLocallyFreeSheaf.relativeDifferentials R X).obj ≅
      ((FiniteLocallyFreeSheaf.pullback e).obj
        (FiniteLocallyFreeSheaf.relativeDifferentials R Y)).obj :=
    eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj R X) ≪≫
      (asIso (relativeDifferentialsPullbackHom H.toCommSq)).symm ≪≫
      eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj e _).trans
        (congrArg (Scheme.Modules.pullback e).obj
          (FiniteLocallyFreeSheaf.relativeDifferentials_obj R Y))).symm
  let cd : (FiniteLocallyFreeSheaf.relativeDifferentials R X).dual ≅
      ((FiniteLocallyFreeSheaf.pullback e).obj
        (FiniteLocallyFreeSheaf.relativeDifferentials R Y)).dual :=
    ObjectProperty.isoMk _ (SheafOfModules.dualIso (R := X.sheaf) c)
  let t : TX ≅ (FiniteLocallyFreeSheaf.FixedRank.pullback e).obj TY :=
    ObjectProperty.isoMk _ (eqToIso hTX ≪≫ cd ≪≫
      (FiniteLocallyFreeSheaf.pullbackDualIso e _).symm ≪≫
      eqToIso ((FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj e TY).trans
        (congrArg (FiniteLocallyFreeSheaf.pullback e).obj hTY)).symm)
  exact ⟨(FiniteLocallyFreeSheaf.determinant X n).mapIso t ≪≫
    ((FiniteLocallyFreeSheaf.pullbackDeterminantIso e n).app TY).symm⟩

end HodgeAtoms
