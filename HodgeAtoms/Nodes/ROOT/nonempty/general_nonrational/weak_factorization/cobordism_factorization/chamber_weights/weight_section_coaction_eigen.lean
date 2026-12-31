module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_monomial_span
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_product_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_equivariance
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.sym2_linearization
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.summand_square_symmetric_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_coaction_eigen.retraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_coaction_eigen.ring_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_coaction_eigen.character_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_coaction_eigen.weight_equation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_coaction_eigen.veronese_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_coaction_eigen.veronese_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_coaction_eigen.veronese_iota

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- A ring homomorphism after an algebra homomorphism takes a scalar multiple to the image of
the scalar times the image of the element. -/
private theorem map_algHom_smul {C D E A : Type*} [CommRing C] [CommRing D] [CommRing E]
    [CommRing A] [Algebra C D] [Algebra C E] (f : D →ₐ[C] E) (g : E →+* A) (c : C) (y : D) :
    g (f (c • y)) = g (algebraMap C E c) * g (f y) := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, map_mul]

/-- The symmetric weight coaction of the Veronese image of a weight section: if `t` is a
homogeneous section of `Sym (Sym² E)` over `W` of degree `d` and symmetric coordinate
weight `d * r` for the induced linearization of `Sym² E`, and `T` is its image in the
symmetric algebra of the sections of `E` over `W` under the quadratic Veronese map and
the chart identifications, then the symmetric weight coaction sends `T` to `T` tensored
with the rank-one character of weight `d * r`. -/
@[blueprint "weight_section_coaction_eigen"]
theorem symmetricWeightCoaction_eq_tmul_of_veroneseImageSection {R : Type} [CommRing R]
    {X : Scheme} (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    [SheafOfModules.IsCoherent
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))]
    (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (W : X.AffineZariskiSite) :
    let q : (G[R] ⊗ Over.mk p).left ⟶ X :=
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p))
    let π : (G[R] ⊗ Over.mk p).left ⟶ (G[R]).left :=
      (Over.forget (S[R])).map (fst (G[R]) (Over.mk p))
    let hG : (G[R]).left = Spec (CommRingCat.of
        (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))) :=
      TauCeti.DiagonalizableGroup.groupScheme_X_left R
        (TauCeti.SplitTorus.characterGroup (Fin 1))
    letI : X.Over (S[R]) := { hom := p }
    letI : Algebra R Γ(X, W.toOpens) :=
      RingHom.toAlgebra (((@Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
        (op W.toOpens)).hom)
    letI : Module R Γ(E, W.toOpens) :=
      Module.compHom _ ((@Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
        (op W.toOpens)).hom
    letI : Module R Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens) :=
      letI : Module Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens)
          Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens) :=
        (((Scheme.Modules.pullback q).obj E).val.obj
          (op (q ⁻¹ᵁ W.toOpens))).isModule
      Module.compHom _
        (((G[R] ⊗ Over.mk p).left.baseRingToStructurePresheaf R).app
          (op (q ⁻¹ᵁ W.toOpens))).hom
    letI : IsScalarTower R Γ(X, W.toOpens) Γ(E, W.toOpens) :=
      ⟨fun r b m ↦ by
        rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_smul]
        rfl⟩
    letI : SMulCommClass R Γ(X, W.toOpens) Γ(E, W.toOpens) :=
      ⟨fun r b m ↦ smul_comm (algebraMap R Γ(X, W.toOpens) r) b m⟩
    let D₀ : QuasicoherentSheaf X := ⟨E, inferInstance⟩
    let D₂ : QuasicoherentSheaf X :=
      ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj E, inferInstance⟩
    ∀ (ρ : Γ(E, W.toOpens) →ₗ[R] Γ(E, W.toOpens) ⊗[R]
        MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))
      (κ : (Γ(E, W.toOpens) ⊗[R]
          MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))) ≃ₗ[R]
        Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens))
      (hρB : ∀ (b : Γ(X, W.toOpens)) (m : Γ(E, W.toOpens)), ρ (b • m) = b • ρ m)
      (hκ1 : ∀ (s : Γ(E, W.toOpens))
          (z : MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))),
        κ (s ⊗ₜ[R] z) =
          (((G[R] ⊗ Over.mk p).left).presheaf.map
            ((q ⁻¹ᵁ W.toOpens).leTop.op)
            (π.appTop (hG.symm ▸
              (Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv z))) •
            (q.pullbackSections E W.toOpens s))
      (hκ2 : ∀ s : Γ(E, W.toOpens),
        κ (ρ s) =
          L.pullbackIso.hom.app (q ⁻¹ᵁ W.toOpens)
            ((((Scheme.Modules.pullbackCongr haq).inv.app E).app (q ⁻¹ᵁ W.toOpens))
              (q.pullbackSections E W.toOpens s)))
      (d : ℕ) (r : ℤ)
      (t : Γ((((gradedSymmetricAlgebra X).obj D₂).obj.X d), W.toOpens))
      (ht : t ∈ symmetricCoordinateWeight p D₂ (sym2Linearization p E L) W.toOpens d
        (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ ((d : ℤ) * r)))
      (T : SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens))
      (hTeq : (gradedSymmetricAlgebraSectionsEquiv D₀ W.property) T =
        (((gradedSymmetricAlgebra X).obj D₀).obj).veroneseSectionsAlgHom 2 W.toOpens
          (CommMon.gradedSectionsGradedHom (quadraticVeroneseAlgebraHom D₀).hom W.toOpens
            (DirectSum.of (fun n ↦ Γ((((gradedSymmetricAlgebra X).obj D₂).obj.X n),
              W.toOpens)) d t))),
      symmetricWeightCoaction ρ hρB T =
        T ⊗ₜ[R] MonoidAlgebra.single
          (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) ((d : ℤ) * r))) (1 : R) := by
  intro q π hG D₀ D₂ ρ κ hρB hκ1 hκ2 d r t ht T hTeq
  set a : (G[R] ⊗ Over.mk p).left ⟶ X :=
    (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) with hadef
  letI : Algebra R Γ(X, W.toOpens) :=
    RingHom.toAlgebra (((@Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
      (op W.toOpens)).hom)
  letI : Module R Γ(E, W.toOpens) :=
    Module.compHom _ ((@Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
      (op W.toOpens)).hom
  letI : Module R Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens) :=
    letI : Module Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens)
        Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens) :=
      (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ W.toOpens))).isModule
    Module.compHom _
      (((G[R] ⊗ Over.mk p).left.baseRingToStructurePresheaf R).app
        (op (q ⁻¹ᵁ W.toOpens))).hom
  letI : IsScalarTower R Γ(X, W.toOpens) Γ(E, W.toOpens) :=
    ⟨fun r b m ↦ by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_smul]
      rfl⟩
  letI : SMulCommClass R Γ(X, W.toOpens) Γ(E, W.toOpens) :=
    ⟨fun r b m ↦ smul_comm (algebraMap R Γ(X, W.toOpens) r) b m⟩
  have hWq : IsAffineOpen (q ⁻¹ᵁ W.toOpens) := isAffineOpen_snd_preimage p W
  haveI : ∀ {P : Scheme} (g : P ⟶ X), SheafOfModules.IsQuasicoherent
      ((Scheme.Modules.pullback g).obj D₂.obj) :=
    fun {P} g => AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback g D₂.obj
  obtain ⟨eΓ, heΓB, heΓH⟩ := ringEquivTensorExists_eigen p W
  set e : Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens) →+*
      (Γ(X, W.toOpens) ⊗[R] MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))) :=
    eΓ.symm.toRingHom with hedef
  have heΓe : ∀ c : Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens), eΓ (e c) = c :=
    fun c => eΓ.apply_symm_apply c
  have heσ : ∀ b : Γ(X, W.toOpens), e ((q.app W.toOpens).hom b) = b ⊗ₜ[R] 1 := by
    intro b
    apply eΓ.injective
    exact (heΓe _).trans (heΓB b).symm
  have hκJ : ∀ (c : Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens))
      (m : Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)),
      κ.symm (c • m) = tensorActLin (e c) (κ.symm m) := fun c m =>
    symm_smul_eq_tensorActLin eΓ
      (fun z => ((G[R] ⊗ Over.mk p).left).presheaf.map ((q ⁻¹ᵁ W.toOpens).leTop.op)
        (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv z)))
      (q.pullbackSections E W.toOpens) heΓB heΓH κ hκ1 c m
  letI : Algebra Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens)
      (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens) ⊗[R]
        MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))) :=
    RingHom.toAlgebra (tensorToSymmetricAlgHom.toRingHom.comp e)
  have hAlg : ∀ c : Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens),
      algebraMap Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens)
          (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens) ⊗[R]
            MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))) c =
        tensorToSymmetricAlgHom (e c) := fun c => by simp [RingHom.algebraMap_toAlgebra]
  set J := symmetricAlgebraRetraction e κ hκJ hAlg with hJdef
  letI : Module Γ(X, W.toOpens)
      Γ(((SheafOfModules.symmetricPower X.sheaf 2).obj E), W.toOpens) :=
    AlgebraicGeometry.Scheme.Modules.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensCarrierAbPresheaf
  set ψM := q.pullbackSections E W.toOpens with hψMdef
  set ψN := q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W.toOpens with hψNdef
  set lamM :=
    (((Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W.toOpens)).map L.pullbackIso.hom).hom).comp
      ((((Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W.toOpens)).map
        ((Scheme.Modules.pullbackCongr haq).inv.app E)).hom).comp ψM) with hlamMdef
  set lamN :=
    (((Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W.toOpens)).map
      (sym2Linearization p E L).pullbackIso.hom).hom).comp
      ((((Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W.toOpens)).map
        ((Scheme.Modules.pullbackCongr haq).inv.app D₂.obj)).hom).comp ψN) with hlamNdef
  have hψMκ : ∀ m : Γ(E, W.toOpens), κ.symm (ψM m) = m ⊗ₜ[R] 1 := by
    intro m
    apply (LinearEquiv.symm_apply_eq κ).mpr
    rw [hκ1 m 1]
    have hone : ∀ {S T : Scheme} (h : S = T), HEq (1 : Γ(S, ⊤)) (1 : Γ(T, ⊤)) := by
      intro S T h
      cases h
      exact HEq.rfl
    have hc1 : hG.symm ▸ (1 : Γ(Spec (CommRingCat.of
        (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))), ⊤)) = 1 := by
      apply eq_of_heq
      refine HEq.trans ?_ (hone hG.symm)
      exact eqRec_heq (φ := fun S : Scheme => Γ(S, ⊤)) hG.symm (1 : Γ(Spec (CommRingCat.of
        (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))), ⊤))
    simp only [map_one, hc1, one_smul]
  have hlamMκ : ∀ m : Γ(E, W.toOpens), κ.symm (lamM m) = ρ m := by
    intro m
    apply (LinearEquiv.symm_apply_eq κ).mpr
    exact (hκ2 m).symm
  set V :=
    SymmetricAlgebra.lift
      (((TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, W.toOpens) Γ(E, W.toOpens) 2).subtype).comp
        (Scheme.Modules.symmetricPowerSectionsIso E W.property 2).inv.hom) with hVdef
  set VC :=
    SymmetricAlgebra.lift
      (((TauCeti.SymmetricAlgebra.homogeneousSubmodule
          Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens)
          ↥(PresheafOfModulesOfCommRing.obj
            (R := ((G[R] ⊗ Over.mk p).left).presheaf)
            ((Scheme.Modules.pullback q).obj E).val (op (q ⁻¹ᵁ W.toOpens))) 2).subtype).comp
        ((Scheme.Modules.symmetricPowerSectionsIso ((Scheme.Modules.pullback q).obj E) hWq 2).inv.hom.comp
          (((Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W.toOpens)).map
            ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E)).hom))) with hVCdef
  set t₁ :=
    (gradedSymmetricAlgebraSectionsEquiv
      ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj E, inferInstance⟩ W.property).symm
      (DirectSum.of _ d t) with ht₁def
  set c : Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens) :=
    ((G[R] ⊗ Over.mk p).left).presheaf.map ((q ⁻¹ᵁ W.toOpens).leTop.op)
      (π.appTop (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ ((d : ℤ) * r))) with hcdef
  set χmono : MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)) :=
    MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) ((d : ℤ) * r)))
      (1 : R) with hχdef
  have hVt : V t₁ = T := by
    apply EquivLike.injective (gradedSymmetricAlgebraSectionsEquiv D₀ W.property)
    rw [hTeq]
    have h2 := gradedSectionsEquiv_veronese_lift E W t₁
    refine h2.trans ?_
    rw [ht₁def, AlgEquiv.apply_symm_apply]
  have hStep2 : SymmetricAlgebra.mapₛₗ lamN t₁ =
      c • SymmetricAlgebra.mapₛₗ ψN t₁ :=
    mapₛₗ_eq_smul_of_gradedCharacterEquation
      ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W a q haq hWq
      (sym2Linearization p E L).pullbackIso.hom d c t
      ((mem_symmetricCoordinateWeight_iff p D₂ (sym2Linearization p E L) W.toOpens d
        (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ ((d : ℤ) * r)) t).mp ht)
      lamN (fun _ => rfl)
  have hJmap2 : ∀ c : Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens),
      J (algebraMap Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens)
          (SymmetricAlgebra Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens)
            ↥(PresheafOfModulesOfCommRing.obj
              (R := ((G[R] ⊗ Over.mk p).left).presheaf)
              ((Scheme.Modules.pullback q).obj E).val (op (q ⁻¹ᵁ W.toOpens)))) c) =
        tensorToSymmetricAlgHom (e c) := by
    intro c
    rw [hJdef]
    exact symmetricAlgebraRetraction_algebraMap e κ hκJ hAlg c
  have hVCι : ∀ y : Γ(((Scheme.Modules.pullback q).obj D₂.obj), q ⁻¹ᵁ W.toOpens),
      VC (SymmetricAlgebra.ι _ _ y) =
        (((Scheme.Modules.symmetricPowerSectionsIso ((Scheme.Modules.pullback q).obj E) hWq 2).inv
          (((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E).app (q ⁻¹ᵁ W.toOpens) y)) :
          SymmetricAlgebra Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens)
            ↥(PresheafOfModulesOfCommRing.obj
              (R := ((G[R] ⊗ Over.mk p).left).presheaf)
              ((Scheme.Modules.pullback q).obj E).val (op (q ⁻¹ᵁ W.toOpens)))) := by
    intro y
    exact SymmetricAlgebra.lift_ι_apply _ y
  letI : Algebra R Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens) :=
    RingHom.toAlgebra (((G[R] ⊗ Over.mk p).left.baseRingToStructurePresheaf R).app
      (op (q ⁻¹ᵁ W.toOpens))).hom
  letI : IsScalarTower R Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens)
      Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens) :=
    ⟨fun r c m ↦ by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_smul]
      rfl⟩
  have hψV : ∀ x : SymmetricAlgebra Γ(X, W.toOpens)
      ((Scheme.Modules.sectionsFunctor W.toOpens).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)),
      J (VC (SymmetricAlgebra.mapₛₗ ψN x)) = (V x) ⊗ₜ[R] 1 := by
    intro x
    refine retraction_veronese_psi ψN V VC J ?_ ?_ x
    · intro b
      refine Eq.trans (hJmap2 _) ?_
      exact (congrArg tensorToSymmetricAlgHom (heσ b)).trans
        (tensorToSymmetricAlgHom_tmul b 1)
    · intro n
      exact retraction_veronese_psi_iota E W q hWq e κ hκJ hAlg J (fun x => rfl) heσ
        hψMκ V VC hVCι (fun n => SymmetricAlgebra.lift_ι_apply _ n) n
  have hlamV : ∀ x : SymmetricAlgebra Γ(X, W.toOpens)
      ((Scheme.Modules.sectionsFunctor W.toOpens).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)),
      J (VC (SymmetricAlgebra.mapₛₗ lamN x)) =
        symmetricWeightCoaction ρ hρB (V x) := by
    intro x
    refine retraction_veronese_lam lamN hρB V VC J ?_ ?_ x
    · intro b
      have hBmap : ∀ b' : Γ(X, W.toOpens),
          algebraMap Γ(X, W.toOpens)
              (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens) ⊗[R]
                MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))) b' =
            (algebraMap Γ(X, W.toOpens)
              (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)) b') ⊗ₜ[R] 1 := by
        intro b'
        simp only [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
          TensorProduct.smul_tmul']
      refine Eq.trans (hJmap2 _) ?_
      refine Eq.trans ((congrArg tensorToSymmetricAlgHom (heσ b)).trans
        (tensorToSymmetricAlgHom_tmul b 1)) ?_
      rw [AlgHom.commutes]
      exact (hBmap b).symm
    · intro n
      have hL2iso : (sym2Linearization p E L).pullbackIso =
          asIso ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E) ≪≫
            (SheafOfModules.symmetricPower ((G[R] ⊗ Over.mk p).left).sheaf 2).mapIso
              L.pullbackIso ≪≫
            (asIso ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E)).symm :=
        sym2Linearization_pullbackIso p E L
      have hL2 : (sym2Linearization p E L).pullbackIso.hom =
          ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E) ≫
            (SheafOfModules.symmetricPower ((G[R] ⊗ Over.mk p).left).sheaf 2).map
              L.pullbackIso.hom ≫
            inv ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E) :=
        congrArg Iso.hom hL2iso
      letI : Algebra R Γ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p), q ⁻¹ᵁ W.toOpens) :=
        inferInstanceAs (Algebra R Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens))
      letI : IsScalarTower R Γ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p), q ⁻¹ᵁ W.toOpens)
          Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens) :=
        inferInstanceAs (IsScalarTower R Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens)
          Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens))
      letI : Algebra Γ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p), q ⁻¹ᵁ W.toOpens)
          (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens) ⊗[R]
            MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))) :=
        RingHom.toAlgebra (tensorToSymmetricAlgHom.toRingHom.comp e)
      exact retraction_veronese_lam_iota E p L W haq hWq e κ hκJ hAlg J (fun x => rfl)
        lamM lamN (fun b => rfl) heσ (fun m => rfl) (fun n' => rfl) ρ hρB hlamMκ hL2
        V VC hVCι (fun n => SymmetricAlgebra.lift_ι_apply _ n) n
  have hec : e c = 1 ⊗ₜ[R] χmono := by
    have hχ0 : rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ ((d : ℤ) * r) =
        hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv χmono := by
      have htop : ∀ y : Γ((G[R]).left, ⊤),
          (G[R]).left.presheaf.map (TopologicalSpace.Opens.leTop ⊤).op y = y := by
        intro y
        have h1 : ((⊤ : (G[R]).left.Opens).leTop).op =
            𝟙 (op (⊤ : (G[R]).left.Opens)) := Subsingleton.elim _ _
        rw [h1]
        simp
      unfold rankOneTorusCharacterOnOpen
      rw [htop, Scheme.Hom.id_appTop]
      simp only [CommRingCat.hom_id, RingHom.id_apply]
      rfl
    apply eΓ.injective
    calc eΓ (e c) = c := heΓe c
      _ = ((G[R] ⊗ Over.mk p).left).presheaf.map ((q ⁻¹ᵁ W.toOpens).leTop.op)
            (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
              χmono)) := by
          rw [hcdef, hχ0]
      _ = eΓ (1 ⊗ₜ[R] χmono) := (heΓH χmono).symm
  have hRHS : J (VC (c • SymmetricAlgebra.mapₛₗ ψN t₁)) = T ⊗ₜ[R] χmono := by
    have h2 := hψV t₁
    rw [hVt] at h2
    refine (map_algHom_smul VC J c _).trans ?_
    refine (congrArg₂ (· * ·) (hJmap2 c) h2).trans ?_
    rw [hec, tensorToSymmetricAlgHom_tmul, Algebra.TensorProduct.tmul_mul_tmul, map_one,
      one_mul, mul_one]
  have h1 := hlamV t₁
  rw [hVt] at h1
  have h3 := congrArg (fun z => J (VC z)) hStep2
  rw [h1, hRHS] at h3
  exact h3

end HodgeAtoms
