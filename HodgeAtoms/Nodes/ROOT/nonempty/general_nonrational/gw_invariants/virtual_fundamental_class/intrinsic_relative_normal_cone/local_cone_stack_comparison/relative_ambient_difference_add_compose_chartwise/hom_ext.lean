module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_relative_diagonal_difference
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.RingTheory.Derivation.Localization
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.FlatFamilyReflection

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "PB" f:arg => Scheme.Modules.pullback f

/-- On an affine scheme, two sections of a sheaf of modules agree once they agree on every
basic open of a global function contained in the open. -/
theorem affineSection_ext_addCompose {W : Scheme.{u}} [IsAffine W] {M : W.Modules} {U : W.Opens}
    {s t : Γ(M, U)}
    (h : ∀ (g : Γ(W, ⊤)) (hg : W.basicOpen g ≤ U),
      M.presheaf.map (homOfLE hg).op s = M.presheaf.map (homOfLE hg).op t) : s = t := by
  refine TopCat.Presheaf.IsSheaf.section_ext M.isSheaf fun x hx ↦ ?_
  obtain ⟨_, ⟨g, rfl⟩, hxg, hgU⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen W)) hx
  exact ⟨_, hgU, hxg, h g hgU⟩

/-- On an affine scheme over `Spec R`, a derivation of the structure sheaf is determined by its
values on global functions. -/
theorem affineDerivation_ext_addCompose (R : CommRingCat.{u}) {W : Scheme.{u}} [IsAffine W]
    [W.Over (Spec R)] {M : W.Modules} {d₁ d₂ : M.Derivation R}
    (h : ∀ a : Γ(W, ⊤), d₁.d (X := Opposite.op ⊤) a = d₂.d (X := Opposite.op ⊤) a) :
    d₁ = d₂ := by
  ext U s
  refine affineSection_ext_addCompose (U := U.unop) fun g hg ↦ ?_
  erw [← d₁.d_map, ← d₂.d_map]
  have : IsLocalization.Away g Γ(W, W.basicOpen g) :=
    (isAffineOpen_top W).isLocalization_basicOpen g
  refine congrFun (IsLocalization.eq_of_leibniz (.powers g)
    (T := Γ(W, W.basicOpen g)) (δ₁ := fun t ↦ d₁.d t)
    (δ₂ := fun t ↦ d₂.d t) (fun x y ↦ d₁.d_mul x y) (fun x y ↦ d₂.d_mul x y) fun a ↦ ?_) _
  erw [d₁.d_map (homOfLE le_top).op a, d₂.d_map (homOfLE le_top).op a, h]

/-- On an affine scheme over `Spec R`, two morphisms out of the relative differentials agree
once they agree on the differentials of global functions. -/
theorem affineDifferentials_hom_ext_addCompose (R : CommRingCat.{u}) {W : Scheme.{u}} [IsAffine W]
    [W.Over (Spec R)] {M : W.Modules} {φ ψ : W.relativeDifferentials R ⟶ M}
    (h : ∀ a : Γ(W, ⊤), φ.app ⊤ ((W.universalDerivation R).d a) =
      ψ.app ⊤ ((W.universalDerivation R).d a)) : φ = ψ := by
  refine (W.relativeDifferentialsHomEquiv R M).injective ?_
  rw [Scheme.relativeDifferentialsHomEquiv_apply, Scheme.relativeDifferentialsHomEquiv_apply]
  exact affineDerivation_ext_addCompose R fun a ↦ h a

set_option backward.isDefEq.respectTransparency false in
/-- Two morphisms out of the pullback of the relative differentials along `j ≫ f` agree once
they agree on pullbacks of differentials of global functions. -/
@[blueprint "relative_ambient_difference_add_compose_chartwise_hom_ext"]
theorem pullbackDifferentials_hom_ext_addCompose (R : CommRingCat.{u}) {W W' Z : Scheme.{u}}
    [IsAffine W] (s : W ⟶ Spec R) [W.Over (Spec R)] (f : W' ⟶ W) (j : Z ⟶ W')
    {C : Z.Modules}
    {φ ψ : (PB j).obj ((PB f).obj (W.relativeDifferentials R)) ⟶ C}
    (h : ∀ a : Γ(W, ⊤),
      φ.app (j ⁻¹ᵁ ⊤)
          (j.pullbackSections ((PB f).obj (W.relativeDifferentials R)) ⊤
            (f.pullbackSectionsLE (W.relativeDifferentials R) ⊤ ⊤ (by simp)
              ((W.universalDerivation R).d a))) =
        ψ.app (j ⁻¹ᵁ ⊤)
          (j.pullbackSections ((PB f).obj (W.relativeDifferentials R)) ⊤
            (f.pullbackSectionsLE (W.relativeDifferentials R) ⊤ ⊤ (by simp)
              ((W.universalDerivation R).d a)))) :
    φ = ψ := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).injective
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  have key : ∀ (θ : (PB j).obj ((PB f).obj (W.relativeDifferentials R)) ⟶ C) (a : Γ(W, ⊤)),
      (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _ θ) ≫
          (Scheme.Modules.pushforwardComp j f).hom.app C).app ⊤
        ((W.universalDerivation R).d a)) =
      θ.app (j ⁻¹ᵁ ⊤)
        (j.pullbackSections ((PB f).obj (W.relativeDifferentials R)) ⊤
          (f.pullbackSectionsLE (W.relativeDifferentials R) ⊤ ⊤ (by simp)
            ((W.universalDerivation R).d a))) := by
    intro θ a
    simp only [Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app,
      Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.Hom.id_app,
      Scheme.Modules.pushforward_map_app, Scheme.Hom.pullbackSectionsLE_top,
      Scheme.Hom.pullbackSections_apply]
    simp
  apply (cancel_mono ((Scheme.Modules.pushforwardComp j f).hom.app C)).mp
  apply affineDifferentials_hom_ext_addCompose R
  intro a
  rw [key φ a, key ψ a, h a]

/-- Two morphisms of sheaves of modules that agree after pullback along every member of a
jointly surjective family of flat morphisms of schemes are equal. -/
@[blueprint "relative_ambient_difference_add_compose_chartwise_flat_hom_ext"]
theorem hom_ext_of_flat_family_addCompose {S : Scheme.{u}} {I : Type u} {X : I → Scheme.{u}}
    (f : ∀ i, X i ⟶ S)
    (hsurj : ∀ s : S, ∃ i, ∃ x : X i, (f i).base x = s) [∀ i, Flat (f i)]
    {M N : S.Modules} (φ ψ : M ⟶ N)
    (h : ∀ i, (Scheme.Modules.pullback (f i)).map φ = (Scheme.Modules.pullback (f i)).map ψ) :
    φ = ψ := by
  have hzero : ∀ i, (Scheme.Modules.pullback (f i)).map (φ - ψ) = 0 := by
    intro i
    rw [CategoryTheory.Functor.map_sub, h i, sub_self]
  have hepi : Epi (Limits.kernel.ι (φ - ψ)) := by
    refine Stacks.Descent.epi_of_forall_epi_pullback f hsurj _ fun i ↦ ?_
    have hpres : PreservesFiniteLimits (Scheme.Modules.pullback (f i)) :=
      Stacks.AlgebraicGeometry.preservesFiniteLimits_modulesPullback_of_flat (f i)
    have hiso : IsIso (Limits.kernel.ι ((Scheme.Modules.pullback (f i)).map (φ - ψ))) := by
      refine ⟨⟨Limits.kernel.lift _ (𝟙 _) ?_, ?_, ?_⟩⟩
      · rw [hzero i]; simp
      · apply (cancel_mono (Limits.kernel.ι _)).mp
        rw [Category.assoc, Limits.kernel.lift_ι, Category.comp_id, Category.id_comp]
      · rw [Limits.kernel.lift_ι]
    have hepi2 : Epi (Limits.kernel.ι ((Scheme.Modules.pullback (f i)).map (φ - ψ))) :=
      inferInstance
    rw [← Limits.PreservesKernel.iso_inv_ι] at hepi2
    exact (CategoryTheory.epi_comp_iff_of_epi (Limits.PreservesKernel.iso (Scheme.Modules.pullback (f i)) (φ - ψ)).inv _).mp hepi2
  have hiso : IsIso (Limits.kernel.ι (φ - ψ)) := isIso_of_mono_of_epi _
  have hinv : (asIso (Limits.kernel.ι (φ - ψ))).inv ≫ Limits.kernel.ι (φ - ψ) = 𝟙 _ :=
    Iso.inv_hom_id _
  have hsub : φ - ψ = 0 := by
    calc φ - ψ = (asIso (Limits.kernel.ι (φ - ψ))).inv ≫
            Limits.kernel.ι (φ - ψ) ≫ (φ - ψ) := by
          rw [← Category.assoc, hinv, Category.id_comp]
      _ = 0 := by rw [Limits.kernel.condition, comp_zero]
  exact sub_eq_zero.mp hsub

end HodgeAtoms.Stack
