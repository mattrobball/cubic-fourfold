module
public import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine
public import HodgeAtoms.Nodes.«def».chow.deformation_space.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.graded_structure_map
import all HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine
import all HodgeAtoms.Nodes.«def».chow.extended_rees_algebra
import all HodgeAtoms.Nodes.«def».chow.extended_rees_presheaf
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.graded_presheaf
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.graded_structure_map

/-! The symbol maps on affine opens and their restriction compatibility. -/

public section
universe u
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory Opposite LaurentPolynomial
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
variable {X : Scheme.{u}}

/-- The Laurent polynomial underlying the convention change has inverted exponents. -/
theorem extendedReesAlgebra.invertEquiv_apply {R : Type*} [CommRing R] (J : Ideal R)
    (f : extendedReesAlgebra J) :
    J.extendedReesAlgebra.val (extendedReesAlgebra.invertEquiv J f) =
      LaurentPolynomial.invert ((extendedReesAlgebra J).val f) := by
  rfl

/-- The symbol map is the library symbol after inverting Laurent exponents. -/
theorem extendedReesAlgebra.symbol_apply {R : Type*} [CommRing R] (J : Ideal R)
    (f : extendedReesAlgebra J) :
    extendedReesAlgebra.symbol J f =
      Ideal.extendedReesAlgebra.toAssociatedGraded J (extendedReesAlgebra.invertEquiv J f) := by
  rfl

/-- The quotient equivalence sends a class to the symbol of any representative. -/
theorem extendedReesAlgebra.quotientEquivGraded_mk {R : Type*} [CommRing R] (J : Ideal R)
    (t : extendedReesAlgebra J) (ht : (t : LaurentPolynomial R) = LaurentPolynomial.T 1)
    (f : extendedReesAlgebra J) :
    extendedReesAlgebra.quotientEquivGraded J t ht (Ideal.Quotient.mk _ f) =
      extendedReesAlgebra.symbol J f := by
  have heq : extendedReesAlgebra.invertEquiv J t = Ideal.extendedReesAlgebra.tInv J := by
    apply Subtype.ext
    have hval := extendedReesAlgebra.invertEquiv_apply J t
    simpa only [Subalgebra.val_apply, ht, LaurentPolynomial.invert_T,
      Ideal.extendedReesAlgebra.coe_tInv] using hval
  have h : Ideal.span {Ideal.extendedReesAlgebra.tInv J} =
      (Ideal.span {t}).map (extendedReesAlgebra.invertEquiv J :
        extendedReesAlgebra J →+* J.extendedReesAlgebra) := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {_} = Ideal.span {extendedReesAlgebra.invertEquiv J t}
    rw [heq]
  change (Ideal.extendedReesAlgebra.quotientEquivAssociatedGraded J)
    (Ideal.quotientEquivAlg (Ideal.span {t}) (Ideal.span {Ideal.extendedReesAlgebra.tInv J})
      (extendedReesAlgebra.invertEquiv J) h (Ideal.Quotient.mk _ f)) =
    Ideal.extendedReesAlgebra.toAssociatedGraded J (extendedReesAlgebra.invertEquiv J f)
  exact (congrArg (Ideal.extendedReesAlgebra.quotientEquivAssociatedGraded J)
    (Ideal.quotientEquivAlg_mk _ (extendedReesAlgebra.invertEquiv J) h f)).trans
      (Ideal.extendedReesAlgebra.quotientEquivAssociatedGraded_mk J _)

/-- The symbol maps form a natural transformation on the affine Zariski site. -/
noncomputable def Scheme.IdealSheafData.extReesSymbol (I : X.IdealSheafData) :
    Scheme.IdealSheafData.extReesPresheaf I ⟶
      affineZariskiSiteToInducedOpens.op ⋙ gradedPresheaf I where
  app U := CommRingCat.ofHom
    (HodgeAtoms.extendedReesAlgebra.symbol (I.ideal ⟨U.unop.1, U.unop.2⟩)).toRingHom
  naturality {U V} f := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change extendedReesAlgebra (I.ideal ⟨U.unop.1, U.unop.2⟩) at x
    let hUV := Scheme.AffineZariskiSite.toOpens_mono f.unop.le
    let φ := (X.presheaf.map (homOfLE hUV).op).hom
    have hle : (I.ideal ⟨U.unop.1, U.unop.2⟩).map φ ≤
        I.ideal ⟨V.unop.1, V.unop.2⟩ :=
      le_of_eq (I.map_ideal (U := ⟨V.unop.1, V.unop.2⟩)
        (V := ⟨U.unop.1, U.unop.2⟩) hUV)
    change HodgeAtoms.extendedReesAlgebra.symbol _
        (HodgeAtoms.extendedReesAlgebra.map φ hle x) =
      Ideal.AssociatedGraded.map φ (Ideal.map_le_iff_le_comap.mp hle)
        (HodgeAtoms.extendedReesAlgebra.symbol _ x)
    apply HodgeAtoms.extendedReesAlgebra.symbol_natural
    intro n
    change (AddMonoidAlgebra.mapRingHom ℤ φ
      ((extendedReesAlgebra (I.ideal ⟨U.unop.1, U.unop.2⟩)).val x)).coeff (-(n : ℤ)) = _
    rw [AddMonoidAlgebra.coeff_mapRingHom, Subalgebra.val_apply]

/-- The symbol transformation preserves the structure maps from the base. -/
theorem Scheme.IdealSheafData.extReesSymbol_structureMap (I : X.IdealSheafData) :
    Scheme.IdealSheafData.extReesStructureMap I ≫ Scheme.IdealSheafData.extReesSymbol I =
      Functor.whiskerLeft affineZariskiSiteToInducedOpens.op (gradedStructureMap I) := by
  apply NatTrans.ext
  funext U
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  let J := I.ideal ⟨U.unop.1, U.unop.2⟩
  change (HodgeAtoms.extendedReesAlgebra.symbol J)
      (algebraMap Γ(X, U.unop.1) (extendedReesAlgebra J) r) =
    algebraMap Γ(X, U.unop.1) J.AssociatedGraded r
  exact (HodgeAtoms.extendedReesAlgebra.symbol J).commutes r

/-- The chartwise symbol sends the deformation parameter to zero. -/
theorem Scheme.IdealSheafData.extReesSymbol_param (I : X.IdealSheafData)
    (W : X.AffineZariskiSite) (j : PUnit.{u + 1}) :
    (Scheme.IdealSheafData.extReesParam I W ≫
      (Scheme.IdealSheafData.extReesSymbol I).app (op W)).hom (MvPolynomial.X j) = 0 := by
  change (HodgeAtoms.extendedReesAlgebra.symbol _)
    ((Scheme.IdealSheafData.extReesParam I W).hom (MvPolynomial.X j)) = 0
  apply HodgeAtoms.extendedReesAlgebra.symbol_parameter
  exact Scheme.IdealSheafData.extReesParam_X I W j

/-- The symbol map is surjective on every affine chart. -/
theorem Scheme.IdealSheafData.extReesSymbol_surjective (I : X.IdealSheafData)
    (W : X.AffineZariskiSite) :
    Function.Surjective ((Scheme.IdealSheafData.extReesSymbol I).app (op W)).hom := by
  change Function.Surjective (HodgeAtoms.extendedReesAlgebra.symbol _)
  exact HodgeAtoms.extendedReesAlgebra.symbol_surjective _

/-- The chartwise kernel of the symbol map is generated by the deformation parameter. -/
theorem Scheme.IdealSheafData.extReesSymbol_ker (I : X.IdealSheafData)
    (W : X.AffineZariskiSite) (j : PUnit.{u + 1}) :
    RingHom.ker ((Scheme.IdealSheafData.extReesSymbol I).app (op W)).hom =
      Ideal.span {(Scheme.IdealSheafData.extReesParam I W).hom (MvPolynomial.X j)} := by
  change RingHom.ker (HodgeAtoms.extendedReesAlgebra.symbol _) = Ideal.span {_}
  apply HodgeAtoms.extendedReesAlgebra.symbol_ker
  exact Scheme.IdealSheafData.extReesParam_X I W j

end HodgeAtoms
