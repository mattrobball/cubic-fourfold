module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import TauCeti.RingTheory.RingHom.Etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Manifold ContDiff AlgebraicGeometry TensorProduct

namespace HodgeAtoms

/-- Étale pullback of B-coordinates gives a cotangent basis on A: the B-coordinate
differentials form a basis at the image, and étaleness transports the basis. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.etale_differential_bijective.cotangent_basis"]
theorem etale_cotangent_basis
    (k : ℕ)
    (A B : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral A.left] [IsIntegral B.left]
    [SmoothOfRelativeDimension k A.hom] [SmoothOfRelativeDimension k B.hom]
    (g : A ⟶ B) (x : ComplexPoint A)
    (U : A.left.Opens) (_hU_mem : x.underlying ∈ U) (hEtU : Etale (U.ι ≫ g.left))
    (V : A.left.Opens)
    (hV_le : V ≤ U ⊓ g.left ⁻¹ᵁ
      (ComplexPoint.localEtaleCoordinates B k (Point.map g x)).ambientCoordinateOpen)
    (hxV : x ∈ Point.overOpen V) :
    (let A_ := A.left.presheaf.stalk x.underlying
     let κ := A.left.residueField x.underlying
     letI : Algebra ℂ Γ(A.left, ⊤) := overSpecAlgebra A ⊤
     letI : Algebra ℂ A_ :=
       ((A.left.presheaf.germ ⊤ x.underlying trivial).hom.comp
         (algebraMap ℂ Γ(A.left, ⊤))).toAlgebra
     letI : Algebra A_ κ := (A.left.residue x.underlying).hom.toAlgebra
     ∃ b : Module.Basis (Fin k) κ (κ ⊗[A_] KaehlerDifferential ℂ A_),
       ∀ i, b i =
         (1 : κ) ⊗ₜ[A_] KaehlerDifferential.D ℂ A_
           (A.left.presheaf.germ V x.underlying hxV
      (A.left.presheaf.map (homOfLE ((le_inf_iff.mp hV_le).2)).op
        (g.left.app _ ((ComplexPoint.localEtaleCoordinates B k (Point.map g x)).ambientCoordinateSection i))))) := by
  let D := ComplexPoint.localEtaleCoordinates B k (Point.map g x)
  have hyD : Point.map g x ∈ Point.overOpen D.ambientCoordinateOpen := by
    simpa only [D, LocalEtaleCoordinates.ambientCoordinateOpen, Scheme.Opens.ι_image_top] using
      ComplexPoint.mem_localEtaleCoordinates B k (Point.map g x)
  have hxV' : x.underlying ∈ V := hxV
  obtain ⟨_, ⟨W, hWaff, rfl⟩, hxW, hWV⟩ :=
    A.left.isBasis_affineOpens.exists_subset_of_mem_open hxV' V.isOpen
  change A.left.Opens at W
  change IsAffineOpen W at hWaff
  have hWU : W ≤ U := hWV.trans (le_inf_iff.mp hV_le).1
  have hEtW : Etale (W.ι ≫ g.left) := by
    let j := A.left.homOfLE hWU
    have hEtj : Etale j := inferInstance
    have hEtcomp : Etale (j ≫ (U.ι ≫ g.left)) := by infer_instance
    simpa only [j, ← Category.assoc, Scheme.homOfLE_ι] using hEtcomp
  have hWpre : W ≤ g.left ⁻¹ᵁ D.ambientCoordinateOpen :=
    hWV.trans (le_inf_iff.mp hV_le).2
  have hDaff : IsAffineOpen D.ambientCoordinateOpen := by
    simpa only [D, LocalEtaleCoordinates.ambientCoordinateOpen,
      Scheme.Opens.ι_image_top] using D.isAffine
  let fB : MvPolynomial (Fin k) ℂ →+* Γ(B.left, D.ambientCoordinateOpen) :=
    (D.neighborhood.ι.appIso ⊤).inv.hom.comp D.coordinateRingHomOnOpen
  have hfB : fB.Etale := by
    dsimp [fB]
    exact RingHom.Etale.respectsIso.1 D.coordinateRingHomOnOpen
      (D.neighborhood.ι.appIso ⊤).symm.commRingCatIsoToRingEquiv
      D.coordinateRingHomOnOpen_etale
  have hfBX (i : Fin k) : fB (MvPolynomial.X i) = D.ambientCoordinateSection i := by
    rfl
  letI : Etale (W.ι ≫ g.left) := hEtW
  have hpre : (⊤ : W.toScheme.Opens) ≤ (W.ι ≫ g.left) ⁻¹ᵁ D.ambientCoordinateOpen := by
    intro z hz
    exact hWpre z.property
  letI : IsAffine W.toScheme := hWaff
  have hmapEt' : ((W.ι ≫ g.left).appLE D.ambientCoordinateOpen ⊤ hpre).hom.Etale :=
    (W.ι ≫ g.left).etale_appLE hDaff (isAffineOpen_top W.toScheme) hpre
  have hImg : W.ι ''ᵁ ⊤ = W := Scheme.Opens.ι_image_top (U := W)
  have hInclIso : IsIso (W.ι.appLE W ⊤ (by simp)) := by
    have hIso : IsIso (W.ι.appLE (W.ι ''ᵁ ⊤) ⊤
        (W.ι.preimage_image_eq ⊤).ge) := by
      rw [← Scheme.Hom.appIso_hom']
      infer_instance
    have hCong := Scheme.Hom.appLE_congr (f := W.ι) (U := W)
      (U' := W.ι ''ᵁ ⊤) (V := ⊤) (V' := ⊤) (by simp) hImg.symm rfl
      (fun {R S} q => IsIso q)
    exact hCong.mpr hIso
  letI : IsIso (W.ι.appLE W ⊤ (by simp)) := hInclIso
  have hcomp : (W.ι ≫ g.left).appLE D.ambientCoordinateOpen ⊤ hpre =
      g.left.appLE D.ambientCoordinateOpen W hWpre ≫ W.ι.appLE W ⊤ (by simp) := by
    symm
    exact Scheme.Hom.appLE_comp_appLE W.ι g.left D.ambientCoordinateOpen W ⊤ hWpre (by simp)
  have hmapEt : (g.left.appLE D.ambientCoordinateOpen W hWpre).hom.Etale := by
    have hcompEt := hmapEt'
    rw [hcomp, CommRingCat.hom_comp,
      RingHom.Etale.respectsIso.cancel_right_isIso] at hcompEt
    exact hcompEt
  let f : MvPolynomial (Fin k) ℂ →+* Γ(A.left, W) :=
    (g.left.appLE D.ambientCoordinateOpen W hWpre).hom.comp fB
  have hf : f.Etale := by
    dsimp [f]
    exact @RingHom.Etale.comp _ _ _ _ _ _ fB
      (g.left.appLE D.ambientCoordinateOpen W hWpre).hom hmapEt hfB
  have hBpre : D.ambientCoordinateOpen ≤ B.hom ⁻¹ᵁ ⊤ := by simp
  have hRestr : D.neighborhood.ι.appTop ≫ (D.neighborhood.ι.appIso ⊤).inv =
      B.left.presheaf.map
        (homOfLE (Set.image_preimage_subset D.neighborhood.ι ⊤)).op := by
    simpa [Scheme.Hom.appTop] using
      (Scheme.Hom.app_appIso_inv D.neighborhood.ι ⊤)
  have hCB : CommRingCat.ofHom MvPolynomial.C ≫ CommRingCat.ofHom fB =
      (Scheme.ΓSpecIso ↧ℂ).inv ≫
        B.hom.appLE ⊤ D.ambientCoordinateOpen hBpre := by
    change (CommRingCat.ofHom MvPolynomial.C ≫
        CommRingCat.ofHom D.coordinateRingHomOnOpen) ≫
        (D.neighborhood.ι.appIso ⊤).inv = _
    rw [D.C_comp_coordinateRingHomOnOpen, Scheme.Hom.comp_appTop]
    repeat' rw [Category.assoc]
    rw [hRestr]
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    rfl
  have hC : CommRingCat.ofHom MvPolynomial.C ≫ CommRingCat.ofHom f =
      (Scheme.ΓSpecIso ↧ℂ).inv ≫ A.hom.appLE ⊤ W (by simp) := by
    calc
      CommRingCat.ofHom MvPolynomial.C ≫ CommRingCat.ofHom f =
          (CommRingCat.ofHom MvPolynomial.C ≫ CommRingCat.ofHom fB) ≫
            g.left.appLE D.ambientCoordinateOpen W hWpre := by
        simp [f, Category.assoc]
      _ = ((Scheme.ΓSpecIso ↧ℂ).inv ≫
          B.hom.appLE ⊤ D.ambientCoordinateOpen hBpre) ≫
            g.left.appLE D.ambientCoordinateOpen W hWpre := by rw [hCB]
      _ = (Scheme.ΓSpecIso ↧ℂ).inv ≫ A.hom.appLE ⊤ W (by simp) := by
        rw [Category.assoc, Scheme.Hom.appLE_comp_appLE, g.w]
  have hVpre : V ≤ g.left ⁻¹ᵁ D.ambientCoordinateOpen :=
    (le_inf_iff.mp hV_le).2
  let sV (i : Fin k) : Γ(A.left, V) :=
    A.left.presheaf.map (homOfLE hVpre).op
      (g.left.app D.ambientCoordinateOpen (D.ambientCoordinateSection i))
  have hfactor : g.left.appLE D.ambientCoordinateOpen V hVpre ≫
        A.left.presheaf.map (homOfLE hWV).op =
      g.left.appLE D.ambientCoordinateOpen W hWpre := by
    exact Scheme.Hom.appLE_map (f := g.left) hVpre (homOfLE hWV).op
  have hcoord (i : Fin k) : f (MvPolynomial.X i) =
      A.left.presheaf.map (homOfLE hWV).op (sV i) := by
    have h := congrArg CommRingCat.Hom.hom hfactor
    have heval := congrArg (fun φ => φ (D.ambientCoordinateSection i)) h
    simpa [f, sV, hfBX, Scheme.Hom.appLE] using heval.symm
  obtain ⟨b, hb⟩ := HodgeAtoms.local_etale_coordinates_cotangent_basis
    A k W hWaff x.underlying hxW f hf hC
  refine ⟨b, ?_⟩
  intro i
  rw [hb i, hcoord i]
  congr 1
  congr 1
  change A.left.presheaf.germ W x.underlying hxW
      (A.left.presheaf.map (homOfLE hWV).op (sV i)) =
    A.left.presheaf.germ V x.underlying hxV' (sV i)
  exact A.left.presheaf.germ_res_apply (homOfLE hWV) x.underlying hxW (sV i)

end HodgeAtoms
