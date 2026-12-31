module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.ample_section_basis_criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism.relative_generation_by_sections.stacks_ample_serre_bridge

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

universe u

namespace HodgeAtoms

/-- Serre generation by all sufficiently high powers of an invertible sheaf whose affine
nonvanishing loci form a basis. -/
@[blueprint "relative_serre_affine_canonical_bound"]
theorem relativeSerreAffineCanonicalBound
    (X : Scheme.{u}) [CompactSpace X]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (hL : HodgeAtoms.HasAffineSectionBasis X L)
    (E : X.Modules) [E.IsQuasicoherent] [E.IsFiniteType] :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ G : (TauCeti.SheafOfModules.tensorProduct X.sheaf E
        (TauCeti.tensorPow L n).obj).GeneratingSections,
        G.IsFiniteType := by
  have hLinv : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty (L.obj.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) := by
    intro x
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L.obj := L.property
    obtain ⟨U, e, hxU⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
    exact ⟨U, hxU, ⟨Scheme.Modules.trivializationCoordinateIso L.obj e⟩⟩
  let P : ℕ → X.Modules := fun n => (TauCeti.tensorPow L n).obj
  let e0 : P 0 ≅ SheafOfModules.unit X.ringCatSheaf := Iso.refl _
  have heS : ∀ n, Nonempty (P (n + 1) ≅ TauCeti.SheafOfModules.tensorProduct X.sheaf (P n) L.obj) := by
    intro n
    have hcl : TauCeti.AlgebraicGeometry.LineBundleClass.mk (TauCeti.tensorPow L (n + 1)) =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct (TauCeti.tensorPow L n) L) := by
      rw [TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow, pow_succ,
        ← TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow,
        ← TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct]
    obtain ⟨e⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mp hcl
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct_obj] at e
    exact ⟨e⟩
  let eS : ∀ n, P (n + 1) ≅ TauCeti.SheafOfModules.tensorProduct X.sheaf (P n) L.obj :=
    fun n => Classical.choice (heS n)
  have hbasis : ∀ (W : X.Opens) (x : X), x ∈ W →
      ∃ (n : ℕ) (s : Γ(P n, ⊤)) (U : X.Opens),
        1 ≤ n ∧ IsAffineOpen U ∧ x ∈ U ∧ U ≤ W ∧
        ∀ y : X, y ∈ U ↔
          ∃ (V : X.Opens) (_ : y ∈ V)
            (e : (P n).over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V)),
            e.hom.val.app (op (Over.mk (𝟙 V)))
              ((P n).presheaf.map V.leTop.op s) = (1 : Γ(X, V)) := by
    intro W x hxW
    obtain ⟨n, K, sK, U, hn, hKclass, hUaff, hxU, hUW, hUiff⟩ := hL W x hxW
    have hKeq : TauCeti.AlgebraicGeometry.LineBundleClass.mk K =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk (TauCeti.tensorPow L n) :=
      hKclass.trans (TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow L n).symm
    obtain ⟨eK⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mp hKeq
    let s : Γ(P n, ⊤) := eK.hom.app ⊤ sK
    refine ⟨n, s, U, hn, hUaff, hxU, hUW, fun y => ?_⟩
    rw [hUiff y]
    constructor
    · rintro ⟨V, hyV, eV, hsV⟩
      let eOverK : K.obj.over V ≅ (P n).over V :=
        { hom := eK.hom.over V
          inv := eK.inv.over V
          hom_inv_id := by
            ext A m
            exact congrArg (fun φ => φ.val.app (op A.unop.left) m) eK.hom_inv_id
          inv_hom_id := by
            ext A m
            exact congrArg (fun φ => φ.val.app (op A.unop.left) m) eK.inv_hom_id }
      let eCoord : (P n).over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V) :=
        eOverK.symm ≪≫ Scheme.Modules.trivializationCoordinateIso K.obj eV
      refine ⟨V, hyV, eCoord, ?_⟩
      have hnat : (P n).presheaf.map V.leTop.op s =
          eK.hom.app V (K.obj.presheaf.map V.leTop.op sK) := by
        have h := congrArg (fun φ => φ sK) (eK.hom.val.naturality V.leTop.op)
        exact h.symm
      have hinv : eK.inv.app V ((P n).presheaf.map V.leTop.op s) =
          K.obj.presheaf.map V.leTop.op sK := by
        rw [hnat]
        exact congrArg (fun φ => φ.app V (K.obj.presheaf.map V.leTop.op sK)) eK.hom_inv_id
      have hgen : (Scheme.Modules.trivializationCoordinateIso K.obj eV).hom.val.app
          (op (Over.mk (𝟙 V))) (Scheme.Modules.trivializationGenerator K.obj eV) =
          (1 : Γ(X, V)) := by
        rw [← Scheme.Modules.trivializationCoordinate_apply]
        exact Scheme.Modules.trivializationCoordinate_trivializationGenerator K.obj eV
      change (Scheme.Modules.trivializationCoordinateIso K.obj eV).hom.val.app
        (op (Over.mk (𝟙 V))) (eK.inv.app V ((P n).presheaf.map V.leTop.op s)) = (1 : Γ(X, V))
      rw [hinv, hsV]
      exact hgen
    · rintro ⟨V, hyV, eCoord, hsV⟩
      let eOverK : K.obj.over V ≅ (P n).over V :=
        { hom := eK.hom.over V
          inv := eK.inv.over V
          hom_inv_id := by
            ext A m
            exact congrArg (fun φ => φ.val.app (op A.unop.left) m) eK.hom_inv_id
          inv_hom_id := by
            ext A m
            exact congrArg (fun φ => φ.val.app (op A.unop.left) m) eK.inv_hom_id }
      let eV : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ K.obj.over V :=
        TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over V) ≪≫
          (eOverK ≪≫ eCoord).symm
      refine ⟨V, hyV, eV, ?_⟩
      apply (Scheme.Modules.trivializationCoordinate K.obj eV (𝟙 V)).injective
      rw [Scheme.Modules.trivializationCoordinate_trivializationGenerator,
        Scheme.Modules.trivializationCoordinate_apply]
      have hci : Scheme.Modules.trivializationCoordinateIso K.obj eV = eOverK ≪≫ eCoord := by
        simp [eV]
      rw [hci]
      have hnat : eK.hom.app V (K.obj.presheaf.map V.leTop.op sK) =
          (P n).presheaf.map V.leTop.op s :=
        congrArg (fun φ => φ sK) (eK.hom.val.naturality V.leTop.op)
      change eCoord.hom.val.app (op (Over.mk (𝟙 V)))
        (eK.hom.app V (K.obj.presheaf.map V.leTop.op sK)) = (1 : Γ(X, V))
      rw [hnat]
      exact hsV
  obtain ⟨n₀, hn₀⟩ :=
    HodgeAtoms.StacksBridge.stacks_ample_serre_generation X L.obj hLinv P e0 eS hbasis E
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨σ, hfin⟩ := hn₀ n hn
  exact ⟨σ, ⟨hfin⟩⟩

end HodgeAtoms
