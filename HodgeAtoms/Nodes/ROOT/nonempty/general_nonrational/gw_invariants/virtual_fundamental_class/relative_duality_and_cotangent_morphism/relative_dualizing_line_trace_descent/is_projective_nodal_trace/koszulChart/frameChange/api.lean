module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.unitScalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_identification.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedAdjunction derivedPullbackComp
  derivedStructureSheaf pullback pullbackComp pullbackCongr pullbackId pullbackObjUnitIso
  pullbackExteriorPowerComparison)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "μ[" A ", " y "]" =>
  ((tildeSelf (R := CommRingCat.of A)).inv ≫
    (tilde.functor (CommRingCat.of A)).map (y • 𝟙 (ModuleCat.of A A)) ≫ (tildeSelf (R := CommRingCat.of A)).hom :
      𝟙_ (Spec (CommRingCat.of A)).Modules ⟶ 𝟙_ (Spec (CommRingCat.of A)).Modules)

/-- The diagram chase for `affineLocalDeterminantIdentification_scale`. -/
theorem line_scale_chase {𝒞 : Type*} [Category 𝒞] {X T V U : 𝒞} (L : X ≅ T) (Θ : T ≅ T) (s : T ⟶ V)
    (ρ : V ⟶ U) (z : U ⟶ U) (h : Θ.hom ≫ s ≫ ρ = s ≫ ρ ≫ z) :
    (L ≪≫ Θ).hom ≫ s ≫ ρ = L.hom ≫ s ≫ ρ ≫ z := by
  rw [Iso.trans_hom, Category.assoc, h]

/-- Changing the two frames of the local determinant line by endomorphisms of the structure sheaf
changes the frame of the line by their composite. -/
theorem affineLocalDeterminantIdentification_scale
    {S W P X : Scheme.{u}} (p : P ⟶ S) (i : W ⟶ P) (d₀ : ℕ)
    (hsmooth : SmoothOfRelativeDimension d₀ p) (hd : 1 ≤ d₀)
    (hi : HodgeAtoms.IsRegularClosedImmersion i)
    (hconormalRank : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧ Nonempty
        (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d₀ - 1))) ≅
          ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
    (f : X ⟶ W) [Flat f] :
    letI : IsClosedImmersion i := hi.1
    let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv S.sheaf P.sheaf).symm ⟨p.c⟩
    let Ω : P.Modules := (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
    let D := (SheafOfModules.exteriorPower W.sheaf d₀).obj ((Scheme.Modules.pullback i).obj Ω)
    ∀ [D.IsQuasicoherent] (eD eD' : (Scheme.Modules.pullback f).obj D ≅ 𝟙_ X.Modules)
      (eC eC' : (Scheme.Modules.pullback f).obj ((SheafOfModules.exteriorPower W.sheaf (d₀ - 1)).obj i.conormal.obj) ≅ 𝟙_ X.Modules)
      (e d : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) (_ : eD'.hom = eD.hom ≫ e) (_ : eC'.inv = d ≫ eC.inv),
    (HodgeAtoms.affineLocalDeterminantIdentification p i d₀ hsmooth hd hi hconormalRank f
        (𝟙_ X.Modules) (𝟙_ X.Modules) eD' eC').hom ≫
      (MonoidalCategory.tensorIso (Iso.refl _) (MonoidalClosed.unitNatIso.app _).symm).hom ≫
        (MonoidalCategory.rightUnitor _).hom =
      (HodgeAtoms.affineLocalDeterminantIdentification p i d₀ hsmooth hd hi hconormalRank f
        (𝟙_ X.Modules) (𝟙_ X.Modules) eD eC).hom ≫
      (MonoidalCategory.tensorIso (Iso.refl _) (MonoidalClosed.unitNatIso.app _).symm).hom ≫
        (MonoidalCategory.rightUnitor _).hom ≫ e ≫ d := by
  intro α Ω D _ eD eD' eC eC' e d he hd'
  have h := affineLocalDeterminantIdentification_congr p i d₀ hsmooth hd hi hconormalRank f
    (𝟙_ X.Modules) (𝟙_ X.Modules) (𝟙_ X.Modules) (𝟙_ X.Modules) eD eC (eD.symm ≪≫ eD') (eC.symm ≪≫ eC')
  have h1 : eD ≪≫ eD.symm ≪≫ eD' = eD' := by simp
  have h2 : eC ≪≫ eC.symm ≪≫ eC' = eC' := by simp
  rw [h1, h2] at h
  have h3 : (eD.symm ≪≫ eD').hom = e := by simp [he]
  have h4 : (eC.symm ≪≫ eC').inv = d := by simp [hd']
  rw [h]
  refine line_scale_chase _ _ _ _ _ ?_
  have key := unitFactors_scale e d
  rw [← h3, ← h4] at key ⊢
  rw [← MonoidalCategory.id_tensorHom] at key
  exact key

/-- The frame of the nodal line depends on the regular sequence only through its ideal. -/
theorem nodalKoszulFrame_heq
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (A : CommRingCat.{u}) (r₀ r : Fin c → A) (h : (Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀))) = (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
    (a : Spec A ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a]
    (k₀ : Spec (CommRingCat.of (A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀))))) ⟶ C) [Flat k₀] (k : Spec (CommRingCat.of (A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶ C) [Flat k] (hk : HEq k₀ k)
    (sq₀ : IsPullback k₀ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀)))))) i a) (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (eE₀ : (pullback k₀).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _) (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _) (hE : HEq eE₀ eE)
    (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
      (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A))
    (hD : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj (((PresheafOfModules.sheafification (𝟙 (Proj (homogeneousSubmodule R M)).ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (projToSpec R M).base).homEquiv
          (Spec (CommRingCat.of R)).sheaf (Proj (homogeneousSubmodule R M)).sheaf).symm
            ⟨(projToSpec R M).c⟩).hom)) : (Proj (homogeneousSubmodule R M)).Modules))).IsQuasicoherent) :
    HEq (nodalKoszulFrame c b f i hi hr hs rank A r₀ a k₀ sq₀ eE₀ t hD) (nodalKoszulFrame c b f i hi hr hs rank A r a k sq eE t hD) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ∀ (I : Ideal A) (k : Spec (CommRingCat.of (A ⧸ I)) ⟶ C) [Flat k] (_ : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) i a)
      (_ : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _), (pullback k).obj (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)) ≅
        tilde (R := CommRingCat.of (A ⧸ I)) (ModuleCat.of (A ⧸ I) (ULift.{u} (A ⧸ I))),
      ∀ (r : Fin c → A) (k : Spec (CommRingCat.of (A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶ C) [Flat k] (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
        (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _), (nodalKoszulFrame c b f i hi hr hs rank A r a k sq eE t hD) = Φ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) k sq eE :=
    ⟨fun I k _ sq eE => by
        let n := c + 1
        let S := Spec (CommRingCat.of R)
        let P := Proj (homogeneousSubmodule R M)
        let p := projToSpec R M
        let L := schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)
        let T := Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))
        let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
          ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
            S.sheaf P.sheaf).symm ⟨p.c⟩
        let Ω : P.Modules := (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
        let eΩ : (SheafOfModules.exteriorPower P.sheaf n).obj Ω ≅ T :=
          (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose
        let chart : LCICurveChart f :=
          { W := C, e := 𝟙 C, etale := inferInstance, P := P, p := p, d := n
            positive := Nat.succ_pos c, smooth := hs, i := i, regular := hr
            comm := hi.trans (Category.id_comp f).symm, conormalRank := rank }
        let D := (SheafOfModules.exteriorPower C.sheaf n).obj ((pullback i).obj Ω)
        let E := (SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj
        letI : D.IsQuasicoherent := hD
        let χ := (pullbackExteriorPowerComparison i n).app Ω
        let hχ : IsIso χ := inferInstance
        let αC := ((pullbackId C).app L).symm ≪≫
          schemeNodalDualizingLine_chartIso (𝟙 S) f f (Category.comp_id f) chart
        let B := A ⧸ I
        let Y := Spec (CommRingCat.of B)
        let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
        let eD : (pullback k).obj D ≅ 𝟙_ Y.Modules :=
          (pullback k).mapIso ((@asIso _ _ _ _ χ hχ).symm ≪≫ (pullback i).mapIso eΩ) ≪≫
            (pullbackComp k i).app T ≪≫ (pullbackCongr sq.w).app T ≪≫
            ((pullbackComp q a).app T).symm ≪≫
            (pullback q).mapIso (t ≪≫ tildeSelf) ≪≫ pullbackObjUnitIso q
        let eLine := affineLocalDeterminantIdentification p i n hs (Nat.succ_pos c) hr rank
          k (𝟙_ Y.Modules) (𝟙_ Y.Modules) eD eE
        exact (pullback k).mapIso αC ≪≫ eLine ≪≫
          MonoidalCategory.tensorIso (Iso.refl _) (MonoidalClosed.unitNatIso.app _).symm ≪≫
          MonoidalCategory.rightUnitor _ ≪≫ tildeSelf.symm ≪≫
          (tilde.functor (CommRingCat.of B)).mapIso
            (ULift.moduleEquiv.toModuleIso :
              ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).symm,
      fun r k _ sq eE => by unfold nodalKoszulFrame; rfl⟩
  rw [hΦ r₀, hΦ r]
  clear hΦ
  revert k₀ k sq₀ sq eE₀ eE
  revert h
  generalize (Ideal.span (Set.range (dotProductEquiv A (Fin c) r₀))) = I₀
  generalize (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) = I
  rintro rfl k₀ _ k _ hk sq₀ sq eE₀ eE hE
  obtain rfl := eq_of_heq hk
  obtain rfl := eq_of_heq hE
  rfl

/-- The diagram chase for the frame of the determinant of the differentials. -/
theorem frameD_scale_chase {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] (F : 𝒜 ⥤ ℬ) {T S U : 𝒜}
    {X₁ X₂ X₃ X₄ U' : ℬ} (a₁ : X₁ ≅ X₂) (a₂ : X₂ ≅ X₃) (a₃ : X₃ ≅ X₄) (a₄ : X₄ ≅ F.obj T) (t : T ≅ S)
    (ψ : S ≅ S) (s : S ≅ U) (n : F.obj U ≅ U') (z : U' ⟶ U')
    (h : F.map (s.inv ≫ ψ.hom ≫ s.hom) ≫ n.hom = n.hom ≫ z) :
    (a₁ ≪≫ a₂ ≪≫ a₃ ≪≫ a₄ ≪≫ F.mapIso ((t ≪≫ ψ) ≪≫ s) ≪≫ n).hom =
      (a₁ ≪≫ a₂ ≪≫ a₃ ≪≫ a₄ ≪≫ F.mapIso (t ≪≫ s) ≪≫ n).hom ≫ z := by
  have h' : F.map ψ.hom ≫ F.map s.hom ≫ n.hom = F.map s.hom ≫ n.hom ≫ z := by
    rw [← h, ← F.map_comp_assoc, ← F.map_comp_assoc, s.hom_inv_id_assoc]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc, h']

/-- The diagram chase for the frame of the nodal line. -/
theorem frameLine_scale_chase {𝒞 : Type*} [Category 𝒞] {X₁ X₂ X₃ X₄ X₅ X₆ X₇ : 𝒞} (x : X₁ ≅ X₂)
    (L L' : X₂ ≅ X₃) (s : X₃ ≅ X₄) (ρ : X₄ ≅ X₅) (w : X₅ ≅ X₆) (w' : X₆ ≅ X₇) (z : X₅ ⟶ X₅) (θ : X₇ ≅ X₇)
    (h : L'.hom ≫ s.hom ≫ ρ.hom = L.hom ≫ s.hom ≫ ρ.hom ≫ z)
    (h' : z ≫ w.hom ≫ w'.hom = (w.hom ≫ w'.hom) ≫ θ.hom) :
    x ≪≫ L' ≪≫ s ≪≫ ρ ≪≫ w ≪≫ w' = (x ≪≫ L ≪≫ s ≪≫ ρ ≪≫ w ≪≫ w') ≪≫ θ := by
  ext1
  have h1 := congrArg (fun y => x.hom ≫ y ≫ w.hom ≫ w'.hom) h
  simp only [Category.assoc, h'] at h1
  simpa only [Iso.trans_hom, Category.assoc] using h1

/-- Multiplying the frame of the twisting sheaf by `y` and the frame of the conormal determinant by the
inverse of `d` multiplies the frame of the nodal line by `y * d`. -/
theorem nodalKoszulFrame_scale
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (A : CommRingCat.{u}) (r : Fin c → A)
    (a : Spec A ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶ C) [Flat k] (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (eE₀ eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
      (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A))
    (hD : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj (((PresheafOfModules.sheafification (𝟙 (Proj (homogeneousSubmodule R M)).ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (projToSpec R M).base).homEquiv
          (Spec (CommRingCat.of R)).sheaf (Proj (homogeneousSubmodule R M)).sheaf).symm
            ⟨(projToSpec R M).c⟩).hom)) : (Proj (homogeneousSubmodule R M)).Modules))).IsQuasicoherent)
    (y d : A) (ψ : ModuleCat.of A A ≅ ModuleCat.of A A) (hψ : ψ.hom = y • 𝟙 _)
    (hE : eE.inv = μ[(A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))), (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) d)] ≫ eE₀.inv)
    (θ : ModuleCat.of (A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) (ULift.{u} (A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ≅
      ModuleCat.of (A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) (ULift.{u} (A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
    (hθ : θ.hom = Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) (y * d) • 𝟙 _) :
    (nodalKoszulFrame c b f i hi hr hs rank A r a k sq eE (t ≪≫ (tilde.functor (CommRingCat.of A)).mapIso ψ) hD) =
      (nodalKoszulFrame c b f i hi hr hs rank A r a k sq eE₀ t hD) ≪≫
        (tilde.functor (CommRingCat.of (A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))).mapIso θ := by
  unfold nodalKoszulFrame
  refine frameLine_scale_chase _ _ _ _ _ _ _
    (μ[(A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))), (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) y)] ≫
      μ[(A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))), (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) d)]) _
    (affineLocalDeterminantIdentification_scale _ _ _ _ _ _ _ _ _ _ _ _
      μ[(A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))), (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) y)]
      μ[(A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))), (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) d)]
      (frameD_scale_chase _ _ _ _ _ _ _ _ _ _ ?_) hE) ?_
  · have h := unitScalar_pullback (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) y
    rw [← hψ] at h
    exact h
  · have h := unitScalar_comp_ulift (A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) (y * d))
    rw [← hθ] at h
    rw [unitScalar_comp, ← map_mul]
    exact h

end HodgeAtoms
