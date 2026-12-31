module

public import HodgeAtoms.Nodes.def.concept.bihomogeneous_hilbert_polynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.polynomial_coefficients_proj_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.sections_tensor_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.segre_pullback_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_basis_o1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.polynomial_coefficients_proj_comparison.api
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

public section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

section Classes

variable {A : Type u} [CommRing A]

variable (A) in
/-- The class of `𝒪(n)` on the projective space with coordinates `I` over `A`. -/
private noncomputable def twistClass (I : Type u) (n : ℤ) :
    LineBundleClass (Proj (MvPolynomial.homogeneousSubmodule I A)) :=
  LineBundleClass.mk ⟨_, Proj.isInvertible_twistingSheaf_polynomial (R := A) (I := I) n⟩

private theorem pullback_mk_eq_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (L : InvertibleSheaf Y)
    (K : InvertibleSheaf X) :
    LineBundleClass.pullback f (LineBundleClass.mk L) = LineBundleClass.mk K ↔
      Nonempty ((Scheme.Modules.pullback f).obj L.obj ≅ K.obj) := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff, InvertibleSheaf.pullback_obj_obj]

private theorem pullback_mk_pullback_eq {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    (h : f ≫ g = k) (L : InvertibleSheaf Z) :
    LineBundleClass.pullback f (LineBundleClass.mk ((InvertibleSheaf.pullback g).obj L)) =
      LineBundleClass.pullback k (LineBundleClass.mk L) := by
  rw [← h, ← LineBundleClass.pullback_comp, LineBundleClass.pullback_mk g]

private theorem twistClass_natCast (I : Type u) (m : ℕ) :
    twistClass A I (m : ℤ) = twistClass A I 1 ^ m := by
  rw [twistClass, twistClass, ← LineBundleClass.mk_objTensorPow, LineBundleClass.mk_eq_mk_iff,
    InvertibleSheaf.objTensorPow_obj]
  exact ⟨(Proj.tensorPowTwistingSheafIso (fun i : I => (MvPolynomial.X i : MvPolynomial I A))
    (fun i => MvPolynomial.X_mem_homogeneousSubmodule i)
    (Proj.iSup_basicOpen_X_eq_top A I) m).symm⟩

/-- If `f^* 𝒪(1)` has class `[L₁][L₂]`, then `f^* 𝒪(m) ≅ L₁^m ⊗ L₂^m`. -/
private theorem nonempty_pullback_twist_iso {X : Scheme.{u}} {I : Type u}
    (f : X ⟶ Proj (MvPolynomial.homogeneousSubmodule I A)) (L₁ L₂ : InvertibleSheaf X)
    (h : LineBundleClass.pullback f (twistClass A I 1) =
      LineBundleClass.mk L₁ * LineBundleClass.mk L₂) (m : ℕ) :
    Nonempty ((Scheme.Modules.pullback f).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I A) (m : ℤ)) ≅
      bihomogeneousTwist X (InvertibleSheaf.trivial X).obj L₁ L₂ m m) := by
  have e : bihomogeneousTwist X (InvertibleSheaf.trivial X).obj L₁ L₂ m m =
      (InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct (InvertibleSheaf.trivial X)
        (TauCeti.tensorPow L₁ m)) (TauCeti.tensorPow L₂ m)).obj := by
    rw [InvertibleSheaf.tensorProduct_obj, InvertibleSheaf.tensorProduct_obj]
    rfl
  rw [e]
  refine (pullback_mk_eq_iff f ⟨_, Proj.isInvertible_twistingSheaf_polynomial (R := A) (I := I) (m : ℤ)⟩ _).1 ?_
  change LineBundleClass.pullback f (twistClass A I (m : ℤ)) = _
  rw [twistClass_natCast, LineBundleClass.pullback_pow, h, LineBundleClass.mk_tensorProduct,
    LineBundleClass.mk_tensorProduct, LineBundleClass.mk_trivial, one_mul,
    LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow, mul_pow]

private theorem pullback_polynomialCoefficients_twistClass (R S I : Type u) [CommRing R]
    [CommRing S] (e : R ≃+* S) :
    LineBundleClass.pullback (polynomialCoefficientsProjComparison R S I e).hom
      (twistClass R I 1) = twistClass S I 1 := by
  refine (pullback_mk_eq_iff _ _ _).2 ?_
  rw [polynomialCoefficientsProjComparison_hom_eq]
  exact ⟨Proj.pullbackTwistingSheafIso _ _
    (fun i : I => (MvPolynomial.X i : MvPolynomial I R))
    (fun i => MvPolynomial.X_mem_homogeneousSubmodule i) (Proj.iSup_basicOpen_X_eq_top R I) 1⟩

private theorem pullback_inv_eq {X Y : Scheme.{u}} (e : X ≅ Y) (a : LineBundleClass Y)
    (b : LineBundleClass X) (h : LineBundleClass.pullback e.hom a = b) :
    LineBundleClass.pullback e.inv b = a := by
  rw [← h, LineBundleClass.pullback_comp, e.inv_hom_id, LineBundleClass.pullback_id]

/-- The coordinate isomorphism `P(F) ≅ Proj Γ(T)[X_I]` identifies `𝒪(1)` with the tautological
`𝒪(1)`. -/
private theorem pullback_basisComparison_inv_twistClass {T : Scheme.{u}} [IsAffine T]
    (F : T.Modules) [hF : F.IsQuasicoherent] {I : Type u} (b : Module.Basis I Γ(T, ⊤) Γ(F, ⊤)) :
    LineBundleClass.pullback (affineBundleBasisComparison T F I b).inv (twistClass Γ(T, ⊤) I 1) =
      LineBundleClass.mk (Stack.schemeTautologicalO1 ⟨F, hF⟩) :=
  pullback_inv_eq _ _ _ ((pullback_mk_eq_iff _ _ _).2
    (affineBundleBasisComparison_pullback_schemeTautologicalO1 F I b))

end Classes

/-- **Twists of the graph of two maps under the Segre embedding.** Let `T` be affine, let `F`, `G`
have bases `bF`, `bG` of global sections, and let `jF : X ⟶ P(F)` and `g : X ⟶ P(G)` agree over
`T`. If the coordinate twisting sheaves pull back along `jF` and `g` to `L₁` and `L₂`, then `𝒪(m)`
pulls back along the graph followed by the Segre embedding to `L₁^m ⊗ L₂^m`. -/
theorem nonempty_segreGraph_pullback_twist_iso {T X : Scheme.{u}} [IsAffine T] (F G : T.Modules)
    [F.IsQuasicoherent] [G.IsQuasicoherent]
    [SheafOfModules.IsFiniteType.{u} F] [SheafOfModules.IsFiniteType.{u} G]
    {I J : Type u} (bF : Module.Basis I Γ(T, ⊤) Γ(F, ⊤)) (bG : Module.Basis J Γ(T, ⊤) Γ(G, ⊤))
    (jF : X ⟶ F.projectiveBundle) (g : X ⟶ G.projectiveBundle)
    (w : jF ≫ F.projectiveBundleπ = g ≫ G.projectiveBundleπ) (L₁ L₂ : InvertibleSheaf X)
    (h₁ : Nonempty ((Scheme.Modules.pullback (jF ≫
        (affineBundleBasisComparison T F I bF).inv)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I Γ(T, ⊤)) 1) ≅ L₁.obj))
    (h₂ : Nonempty ((Scheme.Modules.pullback (g ≫
        (affineBundleBasisComparison T G J bG).inv)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule J Γ(T, ⊤)) 1) ≅ L₂.obj)) (m : ℕ) :
    Nonempty ((Scheme.Modules.pullback (pullback.lift jF g w ≫
        (relativeSegreEmbedding T F G).val ≫
        (affineBundleBasisComparison T (F ⊗ G) (I × J) ((bF.tensorProduct bG).map
          (LinearEquiv.ofBijective (RelativeSegre.sectionsTensorMap T F G ⊤)
            (RelativeSegre.sections_tensor_bijective T F G ⟨⊤, isAffineOpen_top T⟩)))).inv)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (I × J) Γ(T, ⊤)) (m : ℤ)) ≅
      bihomogeneousTwist X (InvertibleSheaf.trivial X).obj L₁ L₂ m m) := by
  refine nonempty_pullback_twist_iso _ L₁ L₂ ?_ m
  let x := pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫
    (affineBundleBasisComparison T F I bF).inv
  let y := pullback.snd F.projectiveBundleπ G.projectiveBundleπ ≫
    (affineBundleBasisComparison T G J bG).inv
  let Lx := (InvertibleSheaf.pullback x).obj
    ⟨_, Proj.isInvertible_twistingSheaf_polynomial (R := Γ(T, ⊤)) (I := I) 1⟩
  let Ly := (InvertibleSheaf.pullback y).obj
    ⟨_, Proj.isInvertible_twistingSheaf_polynomial (R := Γ(T, ⊤)) (I := J) 1⟩
  obtain ⟨e⟩ := RelativeSegre.relativeSegreEmbedding_pullback_twistingSheaf F G bF bG
  have t : Lx.obj ⊗ Ly.obj ≅ (InvertibleSheaf.tensorProduct Lx Ly).obj :=
    (InvertibleSheaf.tensorProductObjIso Lx Ly).symm
  have hS := (pullback_mk_eq_iff _
    ⟨_, Proj.isInvertible_twistingSheaf_polynomial (R := Γ(T, ⊤)) (I := I × J) 1⟩
    (InvertibleSheaf.tensorProduct Lx Ly)).2 ⟨e ≪≫ t⟩
  have h1' := (pullback_mk_eq_iff _
    ⟨_, Proj.isInvertible_twistingSheaf_polynomial (R := Γ(T, ⊤)) (I := I) 1⟩ L₁).2 h₁
  have h2' := (pullback_mk_eq_iff _
    ⟨_, Proj.isInvertible_twistingSheaf_polynomial (R := Γ(T, ⊤)) (I := J) 1⟩ L₂).2 h₂
  have hx : pullback.lift jF g w ≫ x = jF ≫ (affineBundleBasisComparison T F I bF).inv :=
    pullback.lift_fst_assoc _ _ _ _
  have hy : pullback.lift jF g w ≫ y = g ≫ (affineBundleBasisComparison T G J bG).inv :=
    pullback.lift_snd_assoc _ _ _ _
  rw [← LineBundleClass.pullback_comp]
  refine (congrArg (LineBundleClass.pullback (pullback.lift jF g w)) hS).trans ?_
  rw [LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mul, ← h1', ← h2']
  exact congrArg₂ (· * ·) (pullback_mk_pullback_eq hx _) (pullback_mk_pullback_eq hy _)

/-- A map to projective space over `S`, followed by the change of coefficients along `R ≃ S`,
pulls `𝒪(1)` back to the same sheaf. -/
theorem nonempty_polynomialCoefficients_pullback_twist_iso (R S I : Type u) [CommRing R]
    [CommRing S] (e : R ≃+* S) {X : Scheme.{u}}
    (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule I S)) (L : InvertibleSheaf X)
    (h : Nonempty ((Scheme.Modules.pullback j).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I S) 1) ≅ L.obj)) :
    Nonempty ((Scheme.Modules.pullback
        (j ≫ (polynomialCoefficientsProjComparison R S I e).hom)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I R) 1) ≅ L.obj) := by
  refine (pullback_mk_eq_iff _
    ⟨_, Proj.isInvertible_twistingSheaf_polynomial (R := R) (I := I) 1⟩ L).1 ?_
  rw [← LineBundleClass.pullback_comp]
  refine (congrArg (LineBundleClass.pullback j)
    (pullback_polynomialCoefficients_twistClass R S I e)).trans ?_
  exact (pullback_mk_eq_iff _
    ⟨_, Proj.isInvertible_twistingSheaf_polynomial (R := S) (I := I) 1⟩ L).2 h

/-- **Base change of the coordinate twisting sheaf.** Let `h : T ⟶ T'` be a map of affine schemes
and `e : h^* F' ≅ F`. For `g : X ⟶ P(F)`, the coordinate twisting sheaf of `P(F)` pulls back along
`g` to the sheaf which the coordinate twisting sheaf of `P(F')`, with coefficients `R ≃ Γ(T')`,
gives along `X ⟶ P(F) ⟶ P(F')`. -/
theorem nonempty_projectiveBundleMap_pullback_twist_iso {T T' X : Scheme.{u}} [IsAffine T]
    [IsAffine T'] (h : T ⟶ T') (F' : T'.Modules) (F : T.Modules) [hF' : F'.IsQuasicoherent]
    [hF : F.IsQuasicoherent] (e : (Scheme.Modules.pullback h).obj F' ≅ F) {I J R : Type u}
    [CommRing R] (b' : Module.Basis J Γ(T', ⊤) Γ(F', ⊤)) (b : Module.Basis I Γ(T, ⊤) Γ(F, ⊤))
    (γ : Γ(T', ⊤) ≃+* R) (g : X ⟶ F.projectiveBundle) (L : InvertibleSheaf X)
    (hL : Nonempty ((Scheme.Modules.pullback (g ≫ Scheme.Modules.projectiveBundleMap h F' F e.hom ≫
        (polynomialCoefficientsProjComparison Γ(T', ⊤) R J γ ≪≫
          affineBundleBasisComparison T' F' J b').inv)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule J R) 1) ≅ L.obj)) :
    Nonempty ((Scheme.Modules.pullback (g ≫ (affineBundleBasisComparison T F I b).inv)).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I Γ(T, ⊤)) 1) ≅ L.obj) := by
  have hc : LineBundleClass.pullback (polynomialCoefficientsProjComparison Γ(T', ⊤) R J γ ≪≫
      affineBundleBasisComparison T' F' J b').inv (twistClass R J 1) =
      LineBundleClass.mk (Stack.schemeTautologicalO1 ⟨F', hF'⟩) := by
    refine pullback_inv_eq _ _ _ ?_
    rw [Iso.trans_hom, ← LineBundleClass.pullback_comp,
      ← pullback_polynomialCoefficients_twistClass Γ(T', ⊤) R J γ]
    exact congrArg _ ((pullback_mk_eq_iff _ _ _).2
      (affineBundleBasisComparison_pullback_schemeTautologicalO1 F' J b'))
  have hb : LineBundleClass.pullback (Scheme.Modules.projectiveBundleMap h F' F e.hom)
      (LineBundleClass.mk (Stack.schemeTautologicalO1 ⟨F', hF'⟩)) =
      LineBundleClass.mk (Stack.schemeTautologicalO1 ⟨F, hF⟩) := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨(SheafOfModules.isInvertible _).ι.mapIso
      (Stack.schemeTautologicalO1BaseChange h ⟨F', hF'⟩ ⟨F, hF⟩ e)⟩
  refine (pullback_mk_eq_iff _
    ⟨_, Proj.isInvertible_twistingSheaf_polynomial (R := Γ(T, ⊤)) (I := I) 1⟩ L).1 ?_
  have hL' := (pullback_mk_eq_iff _
    ⟨_, Proj.isInvertible_twistingSheaf_polynomial (R := R) (I := J) 1⟩ L).2 hL
  rw [← hL', ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp,
    ← LineBundleClass.pullback_comp]
  exact congrArg (LineBundleClass.pullback g) ((pullback_basisComparison_inv_twistClass F b).trans
    ((congrArg (LineBundleClass.pullback _) hc).trans hb).symm)

end HodgeAtoms
