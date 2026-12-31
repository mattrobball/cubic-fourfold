module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Basic.Complex.Basic
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.Topology.Sheaves.Abelian
import Oka.Algebra.Category.Grp.EpiMono
import Oka.Algebra.Category.ModuleCat.Sheaf.Colimits
import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.finite_support_euler.finite_dimensional_sections.global_sections_fg"]
theorem global_sections_fg
    (Z : Scheme.{0}) [AlgebraicGeometry.IsNoetherian Z] [IsAffine Z]
    [Z.Over (Spec (CommRingCat.of ℂ))]
    [IsFinite (Z ↘ Spec (CommRingCat.of ℂ))]
    (G : Z.Modules) (hG : SheafOfModules.IsCoherent G) :
    Module.Finite Γ(Z, ⊤) Γ(G, ⊤) := open CategoryTheory Limits TopologicalSpace Opposite in by
  classical
  let f := Z ↘ Spec (CommRingCat.of ℂ)
  let a : ℂ →+* Γ(Z, ⊤) :=
    f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let : Algebra ℂ Γ(Z, ⊤) := a.toAlgebra
  have hA : Module.Finite ℂ Γ(Z, ⊤) := by
    exact (f.finite_appTop).comp
      (RingHom.Finite.of_surjective _
        (fun x => ⟨(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom x, by simp⟩))
  let := hA
  have hArtinian : IsArtinianRing Γ(Z, ⊤) := IsArtinianRing.of_finite ℂ _
  let := hArtinian
  have : DiscreteTopology (Spec Γ(Z, ⊤)) :=
    inferInstanceAs (DiscreteTopology (PrimeSpectrum Γ(Z, ⊤)))
  have : Finite (Spec Γ(Z, ⊤)) :=
    inferInstanceAs (Finite (PrimeSpectrum Γ(Z, ⊤)))
  have hDiscrete : DiscreteTopology Z :=
    (Z.isoSpec.inv.homeomorph).discreteTopology
  let := hDiscrete
  have hPoints : Finite Z :=
    Finite.of_injective Z.isoSpec.hom.homeomorph
      Z.isoSpec.hom.homeomorph.injective
  let := hPoints
  have hForget {X : Scheme.{0}} :
      PreservesColimitsOfShape WalkingSpan (SheafOfModules.toSheaf.{0} X.ringCatSheaf) := by
    let S := PresheafOfModules.sheafification.{0} (R := X.ringCatSheaf) (CategoryTheory.CategoryStruct.id X.ringCatSheaf.obj)
    let F := SheafOfModules.toSheaf.{0} X.ringCatSheaf
    have : PreservesColimitsOfShape WalkingSpan (Functor.comp S F) :=
      inferInstanceAs (PreservesColimitsOfShape WalkingSpan
        (Functor.comp (PresheafOfModules.toPresheaf X.ringCatSheaf.obj)
          (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat)))
    refine { preservesColimit := fun {D} => ?_ }
    let T := Functor.comp (SheafOfModules.forget.{0} X.ringCatSheaf)
      (PresheafOfModules.restrictScalars (CategoryTheory.CategoryStruct.id X.ringCatSheaf.obj))
    let D' := Functor.comp D T
    have : PreservesColimit (Functor.comp D' S) F :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves S (colimit.isColimit D'))
        (isColimitOfPreserves (Functor.comp S F) (colimit.isColimit D'))
    exact preservesColimit_of_iso_diagram F
      ((Functor.associator D T S).trans
        ((Functor.isoWhiskerLeft D
          (asIso (PresheafOfModules.sheafificationAdjunction.{0} (R := X.ringCatSheaf)
            (CategoryTheory.CategoryStruct.id X.ringCatSheaf.obj)).counit)).trans
          (Functor.rightUnitor D)))
  have hFree (X : Scheme.{0}) (I : Type) [Finite I] (U : X.Opens) :
      Module.Finite (X.ringCatSheaf.obj.obj (op U))
        ((SheafOfModules.evaluation (R := X.ringCatSheaf) (op U)).obj
          (SheafOfModules.free.{0} (R := X.ringCatSheaf) I)) := by
    let E := SheafOfModules.evaluation (R := X.ringCatSheaf) (op U)
    let : E.Additive := ⟨by intros; rfl⟩
    let e := (PreservesCoproduct.iso E (fun _ : I => SheafOfModules.unit X.ringCatSheaf)).trans
      ((biproduct.isoCoproduct _).symm.trans (ModuleCat.biproductIsoPi _))
    have : Module.Finite (X.ringCatSheaf.obj.obj (op U))
        (E.obj (SheafOfModules.unit X.ringCatSheaf)) := by
      change Module.Finite (X.ringCatSheaf.obj.obj (op U))
        (X.ringCatSheaf.obj.obj (op U))
      infer_instance
    have : Module.Finite (X.ringCatSheaf.obj.obj (op U))
        (I → (E.obj (SheafOfModules.unit X.ringCatSheaf))) := inferInstance
    exact Module.Finite.equiv e.symm.toLinearEquiv
  have hCompatible (X : Scheme.{0}) [DiscreteTopology X] (M : X.Modules)
      (s : ∀ x : X, Γ(M, ⟨{x}, isOpen_discrete _⟩)) :
      TopCat.Presheaf.IsCompatible M.presheaf
        (fun x : X => ⟨{x}, isOpen_discrete _⟩) s := by
    intro x y
    by_cases h : x = y
    · subst y
      rfl
    · have hempty : (⟨{x}, isOpen_discrete _⟩ : X.Opens) ⊓
          ⟨{y}, isOpen_discrete _⟩ = ⊥ := by
        ext z
        change (z = x ∧ z = y) ↔ False
        constructor
        · rintro ⟨rfl, hy⟩
          exact h hy
        · intro hf
          exact hf.elim
      exact TopCat.Sheaf.eq_of_locally_eq' ⟨_, M.isSheaf⟩
        (fun i : Empty => i.elim) _ (fun i => i.elim)
        (by simp [hempty]) _ _ (fun i => i.elim)
  have hEpiSurj (X : Scheme.{0}) [DiscreteTopology X] {M N : X.Modules}
      (p : Quiver.Hom M N) [hEpi : Epi p] : Function.Surjective (p.app ⊤) := by
    let : PreservesColimitsOfShape WalkingSpan
      (SheafOfModules.toSheaf.{0} X.ringCatSheaf) := hForget
    have : Epi ((SheafOfModules.toSheaf.{0} X.ringCatSheaf).map p) :=
      @preserves_epi_of_preservesColimit _ _ _ _
        (SheafOfModules.toSheaf.{0} X.ringCatSheaf) _ _ p (inferInstance) hEpi
    have hp := (TopCat.Sheaf.isLocallySurjective_iff_epi
      ((SheafOfModules.toSheaf.{0} X.ringCatSheaf).map p)).mpr this
    intro t
    have hx (x : X) : ∃ s : Γ(M, ⟨{x}, isOpen_discrete _⟩),
        p.app ⟨{x}, isOpen_discrete _⟩ s =
          N.presheaf.map (homOfLE le_top).op t := by
      obtain ⟨V, i, ⟨s, hs⟩, hxV⟩ := hp.imageSieve_mem t x (by trivial)
      change Γ(M, V) at s
      change p.app V s = N.presheaf.map i.op t at hs
      have hsub : (⟨{x}, isOpen_discrete _⟩ : X.Opens) ≤ V :=
        Set.singleton_subset_iff.mpr hxV
      refine ⟨M.presheaf.map (homOfLE hsub).op s, ?_⟩
      have hn := congr($(p.mapPresheaf.naturality (homOfLE hsub).op).hom s)
      change p.app ⟨{x}, isOpen_discrete _⟩ (M.presheaf.map (homOfLE hsub).op s) =
        N.presheaf.map (homOfLE hsub).op (p.app V s) at hn
      rw [hn, hs, ← N.presheaf.map_comp_apply]
      rfl
    choose s hs using hx
    have hcover : (⊤ : X.Opens) ≤ ⨆ x : X, (⟨{x}, isOpen_discrete _⟩ : X.Opens) := by
      intro x _
      exact Opens.mem_iSup.mpr ⟨x, rfl⟩
    obtain ⟨a, ha, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨_, M.isSheaf⟩
      (fun x : X => ⟨{x}, isOpen_discrete _⟩) ⊤ (fun _ => homOfLE le_top)
      hcover s (hCompatible X M s)
    refine ⟨a, ?_⟩
    apply TopCat.Sheaf.eq_of_locally_eq' ⟨_, N.isSheaf⟩
      (fun x : X => ⟨{x}, isOpen_discrete _⟩) ⊤ (fun _ => homOfLE le_top) hcover
    intro x
    change N.presheaf.map (homOfLE le_top).op (p.app ⊤ a) =
      N.presheaf.map (homOfLE le_top).op t
    have hn := congr($(p.mapPresheaf.naturality (homOfLE (show (⟨{x}, isOpen_discrete _⟩ : X.Opens) ≤ ⊤ from le_top)).op).hom a)
    change p.app ⟨{x}, isOpen_discrete _⟩ (M.presheaf.map (homOfLE le_top).op a) =
      N.presheaf.map (homOfLE le_top).op (p.app ⊤ a) at hn
    rw [← hn, ha x, hs x]
  have hExtend (X : Scheme.{0}) [DiscreteTopology X] (M : X.Modules) (U : X.Opens) :
      Function.Surjective (M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) := by
    intro t
    let s (x : X) : Γ(M, ⟨{x}, isOpen_discrete _⟩) :=
      if hx : x ∈ U then
        M.presheaf.map (homOfLE (Set.singleton_subset_iff.mpr hx)).op t
      else 0
    have hcover : (⊤ : X.Opens) ≤ ⨆ x : X, (⟨{x}, isOpen_discrete _⟩ : X.Opens) := by
      intro x _
      exact Opens.mem_iSup.mpr ⟨x, rfl⟩
    obtain ⟨a, ha, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨_, M.isSheaf⟩
      (fun x : X => ⟨{x}, isOpen_discrete _⟩) ⊤ (fun _ => homOfLE le_top)
      hcover s (hCompatible X M s)
    refine ⟨a, ?_⟩
    have hcoverU : U ≤ ⨆ x : U, (⟨{x.val}, isOpen_discrete _⟩ : X.Opens) := by
      intro x hx
      exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, rfl⟩
    apply TopCat.Sheaf.eq_of_locally_eq' ⟨_, M.isSheaf⟩
      (fun x : U => ⟨{x.val}, isOpen_discrete _⟩) U
      (fun x => homOfLE (Set.singleton_subset_iff.mpr x.property)) hcoverU
    intro x
    change M.presheaf.map _ (M.presheaf.map _ a) = _
    rw [← M.presheaf.map_comp_apply]
    change M.presheaf.map (homOfLE le_top).op a =
      M.presheaf.map (homOfLE (show (⟨{x.val}, isOpen_discrete _⟩ : X.Opens) ≤ U from Set.singleton_subset_iff.mpr x.property)).op t
    rw [ha x.val]
    simp only [s, dite_eq_left x.property]
    rfl
  obtain ⟨q, hq⟩ := hG.1.exists_localGeneratorsData
  have hAt (x : Z) : ∃ i : q.I, x ∈ q.X i := by
    obtain ⟨V, _, hV, hxV⟩ := q.coversTop ⊤ x (by trivial)
    obtain ⟨i, ⟨g⟩⟩ := (Sieve.mem_ofObjects_iff ..).mp hV
    exact ⟨i, (leOfHom g) hxV⟩
  choose ix hix using hAt
  let Uq (i : q.I) : Z.Opens := q.X i
  have hLocal (i : q.I) :
      Module.Finite Γ(Z, (Uq i).ι ''ᵁ ⊤) Γ(G, (Uq i).ι ''ᵁ ⊤) := by
    let U : Z.Opens := Uq i
    let X : Scheme.{0} := U
    let N : X.Modules := G.restrict U.ι
    let : DiscreteTopology X := inferInstanceAs (DiscreteTopology {x : Z // x ∈ U})
    let : (q.generators i).IsFiniteType := hq.isFiniteType i
    let E := Scheme.Modules.overEquiv U
    have hPres : PreservesColimitsOfSize.{0, 0} E.functor := E.toAdjunction.leftAdjoint_preservesColimits
    let eN : E.functor.obj (G.over U) ≅ N :=
      (Scheme.Modules.overFunctorEquiv U).app G
    have hIsoN : IsIso eN.hom := eN.isIso_hom
    have hEpiN : Epi eN.hom := inferInstance
    let σ : N.GeneratingSections :=
      @SheafOfModules.GeneratingSections.ofEpi _ _ _ _ _ _ _ _
        (@SheafOfModules.GeneratingSections.map _ _ _ _ _ _ _ _ _ _ _ _ _
          (q.generators i) E.functor hPres (Iso.refl _)) eN.hom hEpiN
    let : Finite σ.I := (hq.isFiniteType i).finite
    let : Epi σ.π := σ.epi
    have : Module.Finite (X.ringCatSheaf.obj.obj (op ⊤))
        ((SheafOfModules.free.{0} (R := X.ringCatSheaf) σ.I).val.obj (op ⊤)) :=
      hFree X σ.I ⊤
    have hN : Module.Finite Γ(X, ⊤) Γ(N, ⊤) :=
      Module.Finite.of_surjective (σ.π.val.app (op ⊤)).hom (@hEpiSurj X inferInstance (SheafOfModules.free.{0} (R := X.ringCatSheaf) σ.I) N σ.π σ.epi)
    let := hN
    let e := G.restrictAppIso U.ι ⊤
    let l : Γ(N, ⊤) →ₛₗ[(U.ι.appIso ⊤).inv.hom] Γ(G, U.ι ''ᵁ ⊤) :=
      { toFun := e.hom
        map_add' := fun _ _ => e.hom.hom.map_add _ _
        map_smul' := fun r t => G.smul_restrictAppIso_hom_apply U.ι ⊤ r t }
    exact Module.Finite.of_surjective l
      (fun t => ⟨e.inv t, by simp [l]⟩)
  let V (x : Z) : Z.Opens := (Uq (ix x)).ι ''ᵁ ⊤
  let A (x : Z) := Γ(Z, V x)
  let B (x : Z) := Γ(G, V x)
  let r (x : Z) : Γ(Z, ⊤) →+* A x :=
    (Z.presheaf.map (homOfLE (show V x ≤ ⊤ from le_top)).op).hom
  let : ∀ x, Algebra Γ(Z, ⊤) (A x) := fun x => (r x).toAlgebra
  let : ∀ x, Module Γ(Z, ⊤) (B x) := fun x => Module.compHom (B x) (r x)
  let : ∀ x, IsScalarTower Γ(Z, ⊤) (A x) (B x) :=
    fun x => IsScalarTower.of_compHom Γ(Z, ⊤) (A x) (B x)
  have hAfinite (x : Z) : Module.Finite Γ(Z, ⊤) (A x) := by
    have hs := hExtend Z (SheafOfModules.unit Z.ringCatSheaf) (V x)
    change Function.Surjective (r x) at hs
    exact RingHom.Finite.of_surjective (r x) hs
  have hBfinite (x : Z) : Module.Finite Γ(Z, ⊤) (B x) := by
    let := hAfinite x
    let : Module.Finite (A x) (B x) := hLocal (ix x)
    exact Module.Finite.trans (A x) (B x)
  let : ∀ x, Module.Finite Γ(Z, ⊤) (B x) := hBfinite
  let l : Γ(G, ⊤) →ₗ[Γ(Z, ⊤)] (∀ x : Z, B x) :=
    { toFun := fun s x => G.presheaf.map (homOfLE (show V x ≤ ⊤ from le_top)).op s
      map_add' := fun s t => funext fun x => map_add _ _ _
      map_smul' := fun a s => funext fun x => G.map_smul (homOfLE le_top) a s }
  have hcover : (⊤ : Z.Opens) ≤ ⨆ x : Z, V x := by
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, by simpa [V, Uq] using hix x⟩
  have hinj : Function.Injective l := by
    intro s t h
    apply TopCat.Sheaf.eq_of_locally_eq' ⟨_, G.isSheaf⟩ V ⊤
      (fun _ => homOfLE le_top) hcover
    intro x
    exact congrFun h x
  have hNoethC : _root_.IsNoetherian ℂ Γ(Z, ⊤) := inferInstance
  have : IsNoetherianRing Γ(Z, ⊤) := isNoetherian_of_tower ℂ hNoethC
  have : Module.Finite Γ(Z, ⊤) (∀ x : Z, B x) := inferInstance
  exact Module.Finite.of_injective l hinj

end HodgeAtoms
