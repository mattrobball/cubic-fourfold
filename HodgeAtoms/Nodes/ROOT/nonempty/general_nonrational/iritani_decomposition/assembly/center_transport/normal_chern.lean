module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Equivalence
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class_eq_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.chern_class_iso_invariant

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The first Chern class of the normal bundle is carried by an isomorphism of centers: if `N` is
dual to the conormal sheaf of `Y → Z → X` and `N'` to that of `Z → X`, with `e : Y ≅ Z`, then
`c₁(N)` is the pullback of `c₁(N')` along `e`. -/
theorem algebraicVectorBundleFirstChernClass_normal_iso_pullback
    (Y Z : SmoothProjectiveComplexVariety) {V : Scheme} (e : Y.over ≅ Z.over)
    (i : Z.scheme ⟶ V) [IsClosedImmersion i] (r : ℕ)
    (N : FiniteLocallyFreeSheaf.FixedRank Y.scheme r)
    (N' : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
    (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (e.hom.left ≫ i)).obj))
    (hN' : Nonempty (N'.1.obj ≅ SheafOfModules.dual (Scheme.Hom.conormal i).obj))
    (dY dZ : ℕ) [SmoothOfRelativeDimension dY Y.over.hom] [SmoothOfRelativeDimension dZ Z.over.hom]
    [SecondCountableTopology (ComplexPoint Y.over)]
    [SecondCountableTopology (ComplexPoint Z.over)] :
    algebraicVectorBundleFirstChernClass Y.over dY r N =
      Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap e.hom))
        (algebraicVectorBundleFirstChernClass Z.over dZ r N') := by
  -- The conormal sheaf of `e.hom.left ≫ i` is the pullback of the conormal sheaf of `i`.
  let hcon : (Scheme.Hom.conormal (e.hom.left ≫ i)).obj ≅
      (Scheme.Modules.pullback e.hom.left).obj (Scheme.Hom.conormal i).obj :=
    (Scheme.Hom.conormalObjIsoPullbackKer (e.hom.left ≫ i)) ≪≫
      eqToIso (congrArg (fun I : V.IdealSheafData ↦
        (Scheme.Modules.pullback (e.hom.left ≫ i)).obj I.sheaf)
        (Scheme.Hom.ker_comp_of_isIso e.hom.left i)) ≪≫
      ((Scheme.Modules.pullbackComp e.hom.left i).app (i.ker.sheaf)).symm ≪≫
      (Scheme.Modules.pullback e.hom.left).mapIso
        (Scheme.Hom.conormalObjIsoPullbackKer i).symm
  -- The dual of a module pullback along an isomorphism is the pullback of the dual.
  let hdual : (Scheme.Modules.pullback e.hom.left).obj (Scheme.Hom.conormal i).obj.dual ≅
      ((Scheme.Modules.pullback e.hom.left).obj (Scheme.Hom.conormal i).obj).dual := by
    let A : Z.scheme.Modules := (Scheme.Hom.conormal i).obj
    letI hτ : IsIso ((Scheme.Modules.pullback e.hom.left).ihomComparison A) :=
      CategoryTheory.Functor.ihomComparison_isIso_of_equivalence
        (Scheme.Modules.pullback e.hom.left) A
    let τ := (Scheme.Modules.pullback e.hom.left).ihomComparison A
    let fwd := τ.app (𝟙_ Z.scheme.Modules)
    let bwd := (inv τ).app (𝟙_ Z.scheme.Modules)
    have hfwd : fwd ≫ bwd = 𝟙 _ := by
      dsimp [bwd, fwd, τ, A]
      rw [← NatTrans.comp_app, IsIso.hom_inv_id, NatTrans.id_app]
      rfl
    have hbwd : bwd ≫ fwd = 𝟙 _ := by
      dsimp [bwd, fwd, τ, A]
      rw [← NatTrans.comp_app, IsIso.inv_hom_id, NatTrans.id_app]
      rfl
    exact (⟨fwd, bwd, hfwd, hbwd⟩ : _ ≅ _) ≪≫
      (ihom ((Scheme.Modules.pullback e.hom.left).obj A)).mapIso
        (Scheme.Modules.pullbackObjUnitIso e.hom.left)
  have hφ : (Scheme.Modules.pullback e.hom.left).obj N'.1.obj ≅ N.1.obj :=
    (Scheme.Modules.pullback e.hom.left).mapIso hN'.some ≪≫
      hdual ≪≫
      _root_.SheafOfModules.dualIso hcon.symm ≪≫
      hN.some.symm
  have hψ₁ : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback e.hom.left).obj N'.1 ≅
      N.1 :=
    ObjectProperty.isoMk _
      (eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
        e.hom.left N'.1) ≪≫ hφ)
  have hψ₂ : (FiniteLocallyFreeSheaf.FixedRank.pullback e.hom.left).obj N' ≅ N :=
    ObjectProperty.isoMk _
      (eqToIso (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj e.hom.left N') ≪≫ hψ₁)
  have hdet : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom.left).obj
        ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N') ≅
      (FiniteLocallyFreeSheaf.determinant Y.scheme r).obj N :=
    (FiniteLocallyFreeSheaf.pullbackDeterminantIso e.hom.left r).app N' ≪≫
      (FiniteLocallyFreeSheaf.determinant Y.scheme r).mapIso hψ₂
  rw [algebraicVectorBundleFirstChernClass_eq_determinant Y.over dY r N,
    algebraicVectorBundleFirstChernClass_eq_determinant Z.over dZ r N']
  change algebraicLineBundleFirstChernClass Y.over dY ((FiniteLocallyFreeSheaf.determinant Y.scheme r).obj N)
      = Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap e.hom))
        (algebraicLineBundleFirstChernClass Z.over dZ ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N'))
  rw [algebraicLineBundleFirstChernClass_pullback Y.over Z.over dY dZ e.hom
      ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N'),
    algebraicLineBundleFirstChernClass_eq_of_iso Y.over dY hdet]

end HodgeAtoms
