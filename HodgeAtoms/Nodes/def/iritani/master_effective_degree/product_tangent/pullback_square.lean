module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangent_determinant
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_cotangent.pullback_square
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.dual_determinant
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.split_sequence
import TauCeti.AlgebraicGeometry.Modules.Biprod
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

universe u

namespace HodgeAtoms

variable (R : Type u) [CommRing R]

/-- The tangent determinant is the determinant of a sheaf of constant rank that is the dual of the
sheaf of relative differentials. -/
theorem exists_tangentDeterminant_eq (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of R))] (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (CommRingCat.of R))]
    [Smooth (X ↘ Spec (CommRingCat.of R))] :
    ∃ E : FiniteLocallyFreeSheaf.FixedRank X n,
      E.obj = (FiniteLocallyFreeSheaf.relativeDifferentials R X).dual ∧
        tangentDeterminant (R := R) (X := X) n =
          (FiniteLocallyFreeSheaf.determinant X n).obj E :=
  ⟨⟨(FiniteLocallyFreeSheaf.relativeDifferentials R X).dual,
    (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).2 fun x =>
      (FiniteLocallyFreeSheaf.rank_dual_apply _ x).trans
        (FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R n x)⟩, rfl, rfl⟩

/-- The tangent determinant of a fibre product of smooth schemes over an affine base is the
product of the pulled back tangent determinants of the two factors. -/
theorem tangentDeterminant_pullback_square {X Y P : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of R))] [Y.Over (Spec (CommRingCat.of R))]
    [P.Over (Spec (CommRingCat.of R))] (a : P ⟶ X) (b : P ⟶ Y)
    [a.IsOver (Spec (CommRingCat.of R))] [b.IsOver (Spec (CommRingCat.of R))]
    (hp : IsPullback a b (X ↘ Spec (CommRingCat.of R)) (Y ↘ Spec (CommRingCat.of R)))
    (m n : ℕ) [SmoothOfRelativeDimension m (X ↘ Spec (CommRingCat.of R))]
    [SmoothOfRelativeDimension n (Y ↘ Spec (CommRingCat.of R))]
    [SmoothOfRelativeDimension (m + n) (P ↘ Spec (CommRingCat.of R))] :
    Nonempty (tangentDeterminant (R := R) (X := P) (m + n) ≅
      InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback a).obj (tangentDeterminant (R := R) (X := X) m))
        ((InvertibleSheaf.pullback b).obj (tangentDeterminant (R := R) (X := Y) n))) := by
  haveI : Smooth (X ↘ Spec (CommRingCat.of R)) := SmoothOfRelativeDimension.smooth m _
  haveI : Smooth (Y ↘ Spec (CommRingCat.of R)) := SmoothOfRelativeDimension.smooth n _
  haveI : Smooth (P ↘ Spec (CommRingCat.of R)) := SmoothOfRelativeDimension.smooth (m + n) _
  obtain ⟨TX, hTX, hX⟩ := exists_tangentDeterminant_eq R X m
  obtain ⟨TY, hTY, hY⟩ := exists_tangentDeterminant_eq R Y n
  obtain ⟨TP, hTP, hP⟩ := exists_tangentDeterminant_eq R P (m + n)
  rw [hX, hY, hP]
  haveI := isIso_cotangentMap_sum R a b hp
  obtain ⟨g, h0, hg⟩ := exists_shortExact_of_isIso_biprodDesc (cotangentMap R a) (cotangentMap R b)
  have e : ∀ {W : Scheme.{u}} [W.Over (Spec (CommRingCat.of R))]
      [Smooth (W ↘ Spec (CommRingCat.of R))] (q : P ⟶ W),
      ((FiniteLocallyFreeSheaf.pullback q).obj
        (FiniteLocallyFreeSheaf.relativeDifferentials R W)).obj =
        (Scheme.Modules.pullback q).obj (W.relativeDifferentials R) := fun {W} _ _ q =>
    (FiniteLocallyFreeSheaf.pullback_obj_obj q _).trans
      (congrArg (Scheme.Modules.pullback q).obj
        (FiniteLocallyFreeSheaf.relativeDifferentials_obj R W))
  obtain ⟨f', g', h0', hseq⟩ := exists_shortExact_of_iso hg (eqToIso (e b))
    (eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj R P)) (eqToIso (e a))
  have d : ∀ {W : Scheme.{u}} [W.Over (Spec (CommRingCat.of R))]
      [Smooth (W ↘ Spec (CommRingCat.of R))] (q : P ⟶ W) (k : ℕ)
      (E : FiniteLocallyFreeSheaf.FixedRank W k),
      E.obj = (FiniteLocallyFreeSheaf.relativeDifferentials R W).dual →
      Nonempty (((FiniteLocallyFreeSheaf.FixedRank.pullback q).obj E).obj.obj ≅
        ((FiniteLocallyFreeSheaf.pullback q).obj
          (FiniteLocallyFreeSheaf.relativeDifferentials R W)).dual.obj) := fun {W} _ _ q k E hE =>
    ⟨(ObjectProperty.ι _).mapIso
      (eqToIso ((FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj q E).trans
        (congrArg (FiniteLocallyFreeSheaf.pullback q).obj hE)) ≪≫
        FiniteLocallyFreeSheaf.pullbackDualIso q _)⟩
  obtain ⟨eX⟩ := d a m TX hTX
  obtain ⟨eY⟩ := d b n TY hTY
  obtain ⟨φ⟩ := determinant_iso_of_dual_shortExact rfl _ _ _ f' g' h0' hseq
    ((FiniteLocallyFreeSheaf.FixedRank.pullback b).obj TY) TP
    ((FiniteLocallyFreeSheaf.FixedRank.pullback a).obj TX) eY
    (eqToIso (congrArg ObjectProperty.FullSubcategory.obj hTP)) eX
  exact ⟨φ ≪≫ InvertibleSheaf.tensorProductCongrLeft
      ((FiniteLocallyFreeSheaf.pullbackDeterminantIso a m).app TX).symm ≪≫
    InvertibleSheaf.tensorProductCongrRight
      ((FiniteLocallyFreeSheaf.pullbackDeterminantIso b n).app TY).symm⟩

end HodgeAtoms
