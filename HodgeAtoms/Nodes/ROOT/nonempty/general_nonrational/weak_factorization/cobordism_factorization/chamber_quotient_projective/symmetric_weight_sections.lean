module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_monomial_span
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_product_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_coaction_eigen.weight_equation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_coaction_eigen.veronese_iota
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_coaction_eigen.ring_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_coaction_eigen.character_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_coaction_eigen.retraction

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- The rank-one torus character on the whole torus is the monomial of its weight. -/
private theorem rankOneTorusCharacterOnOpen_id_top (R : Type) [CommRing R] (b : ℤ) :
    rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ b =
      (TauCeti.DiagonalizableGroup.groupScheme_X_left R
          (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
        (Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b))
            (1 : R)) := by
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

/-- A section of a weight summand of a linearized quasi-coherent sheaf, read in degree one of
its graded symmetric algebra, lies in the degree-one coordinate weight space of the same
weight. -/
@[blueprint "summand_section_symmetric_coordinate_weight"]
theorem summand_mem_symmetricCoordinateWeight_one {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (W : X.AffineZariskiSite) (b : ℤ)
    (s : Γ((Wd.summand b).toSheafOfModules, W.toOpens)) :
    (gradedSymmetricAlgebraXOneIso ⟨E, inferInstance⟩).inv.app W.toOpens
        (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens s) ∈
      symmetricCoordinateWeight p ⟨E, inferInstance⟩ L W.toOpens 1
        (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ b) := by
  letI : X.Over (S[R]) := ⟨p⟩
  letI : ∀ U : X.Opens, Module R (E.val.obj (op U)) := fun U ↦
    letI : Module Γ(X, U) (E.val.obj (op U)) := (E.val.obj (op U)).isModule
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U)).hom
  letI : SMulCommClass R Γ(X, W.toOpens)
      ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
        ⟨W.toOpens, W.property⟩) :=
    ⟨fun r b m ↦ by
      show (((@Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
          (Opposite.op W.toOpens)).hom r) • (b • m) =
        b • (((( @Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
          (Opposite.op W.toOpens)).hom r) • m)
      rw [← mul_smul, ← mul_smul, mul_comm]⟩
  set a : (G[R] ⊗ Over.mk p).left ⟶ X :=
    (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) with hadef
  set q : (G[R] ⊗ Over.mk p).left ⟶ X :=
    (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)) with hqdef
  obtain ⟨ρ0, κ0, -, hρincl0, hκ10, hκ20⟩ :=
    exists_symmetricWeightCoaction_data p E L haq Wd W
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
  haveI : ∀ {P : Scheme} (g : P ⟶ X), SheafOfModules.IsQuasicoherent
      ((Scheme.Modules.pullback g).obj E) :=
    fun {P} g => AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback g E
  set v := Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens s with hvdef
  set c : Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens) :=
    ((G[R] ⊗ Over.mk p).left).presheaf.map ((q ⁻¹ᵁ W.toOpens).leTop.op)
      (((Over.forget (S[R])).map (fst (G[R]) (Over.mk p))).appTop
        (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ b)) with hcdef
  have hle : q ⁻¹ᵁ W.toOpens ≤ a ⁻¹ᵁ W.toOpens := by rw [haq]
  have key : L.pullbackIso.hom.app (q ⁻¹ᵁ W.toOpens)
        (a.pullbackSectionsLE E W.toOpens (q ⁻¹ᵁ W.toOpens) hle v) =
      c • q.pullbackSections E W.toOpens v := by
    rw [pullbackSectionsLE_eq_pullbackCongr_inv_eigen a q haq E W.toOpens v]
    have h1 := hκ20 v
    have h2 := hρincl0 b s
    have h3 := hκ10 v (MonoidAlgebra.single
      (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) (1 : R))
    rw [hcdef, rankOneTorusCharacterOnOpen_id_top]
    exact h1.symm.trans ((congrArg κ0 h2).trans h3)
  rw [mem_symmetricCoordinateWeight_iff, gradedSymmetricCharacterEquation_iff,
    symmetricPowerCharacterEquation_iff]
  refine (sectionCharacterEquation_iff _ _ _ _ _ _ _ _ _).mpr ⟨hle, ?_⟩
  have happ : ∀ {Z : Scheme} {M N K : Z.Modules} {U : Z.Opens} (φ : M ⟶ N) (ψ : N ⟶ K)
      (y : Γ(M, U)), Scheme.Modules.Hom.app (φ ≫ ψ) U y =
        Scheme.Modules.Hom.app ψ U (Scheme.Modules.Hom.app φ U y) := by
    intro Z M N K U φ ψ y
    simp only [Scheme.Modules.Hom.app_apply]
    rfl
  set oX := (SheafOfModules.symmetricPowerOneIso X.sheaf).app E with hoX
  set s₂ := (eqToHom (gradedSymmetricAlgebra_obj_obj_X ⟨E, inferInstance⟩ 1)).app W.toOpens
    ((gradedSymmetricAlgebraXOneIso ⟨E, inferInstance⟩).inv.app W.toOpens v) with hs₂def
  have hs₂ : Scheme.Modules.Hom.app (M := (SheafOfModules.symmetricPower X.sheaf 1).obj E)
      (N := E) oX.hom W.toOpens s₂ = v := by
    have h1 : (gradedSymmetricAlgebraXOneIso ⟨E, inferInstance⟩).inv ≫
        eqToHom (gradedSymmetricAlgebra_obj_obj_X ⟨E, inferInstance⟩ 1) = oX.inv := by
      rw [gradedSymmetricAlgebraXOneIso_inv]
      refine (Category.assoc _ _ _).trans ?_
      exact (congrArg (fun f => (SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app E ≫ f)
        ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.comp_id _)
    have h2 : s₂ = Scheme.Modules.Hom.app (M := E)
        (N := (SheafOfModules.symmetricPower X.sheaf 1).obj E) oX.inv W.toOpens v := by
      rw [hs₂def, ← h1]
      exact (happ _ _ v).symm
    rw [h2]
    refine (happ (M := E) (N := (SheafOfModules.symmetricPower X.sheaf 1).obj E) (K := E)
      oX.inv oX.hom v).symm.trans ?_
    have h3 : (oX.inv ≫ oX.hom : E ⟶ E) = 𝟙 E := oX.inv_hom_id
    exact congrArg (fun f : E ⟶ E => Scheme.Modules.Hom.app f W.toOpens v) h3
  set oA := (SheafOfModules.symmetricPowerOneIso ((G[R] ⊗ Over.mk p).left).sheaf).app
    ((Scheme.Modules.pullback a).obj E) with hoA
  set oQ := (SheafOfModules.symmetricPowerOneIso ((G[R] ⊗ Over.mk p).left).sheaf).app
    ((Scheme.Modules.pullback q).obj E) with hoQ
  have n1 : (SheafOfModules.symmetricPower ((G[R] ⊗ Over.mk p).left).sheaf 1).map
        L.pullbackIso.hom ≫ oQ.hom = oA.hom ≫ L.pullbackIso.hom :=
    (SheafOfModules.symmetricPowerOneIso ((G[R] ⊗ Over.mk p).left).sheaf).hom.naturality
      L.pullbackIso.hom
  have n2 : (Scheme.Modules.pullbackSymmetricPowerComparison a 1).app E ≫ oA.hom =
      (Scheme.Modules.pullback a).map oX.hom :=
    Scheme.Modules.pullbackSymmetricPowerComparison_app_comp_symmetricPowerOneIso a E
  have n3 : (Scheme.Modules.pullbackSymmetricPowerComparison q 1).app E ≫ oQ.hom =
      (Scheme.Modules.pullback q).map oX.hom :=
    Scheme.Modules.pullbackSymmetricPowerComparison_app_comp_symmetricPowerOneIso q E
  have n4 : ((Scheme.Modules.pullbackSymmetricPowerComparison a 1).app E ≫
        (SheafOfModules.symmetricPower ((G[R] ⊗ Over.mk p).left).sheaf 1).map
          L.pullbackIso.hom) ≫ oQ.hom =
      (Scheme.Modules.pullback a).map oX.hom ≫ L.pullbackIso.hom := by
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun f => (Scheme.Modules.pullbackSymmetricPowerComparison a 1).app E ≫ f) n1).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ L.pullbackIso.hom) n2)))
  have hinj : Function.Injective
      (Scheme.Modules.Hom.app oQ.hom (q ⁻¹ᵁ W.toOpens)) := by
    refine Function.LeftInverse.injective
      (g := Scheme.Modules.Hom.app oQ.inv (q ⁻¹ᵁ W.toOpens)) (fun y => ?_)
    exact (happ oQ.hom oQ.inv y).symm.trans
      (congrArg (fun f => Scheme.Modules.Hom.app f (q ⁻¹ᵁ W.toOpens) y) oQ.hom_inv_id)
  apply hinj
  refine (happ _ _ _).symm.trans ((congrArg (fun f => Scheme.Modules.Hom.app f
    (q ⁻¹ᵁ W.toOpens) (a.pullbackSectionsLE _ W.toOpens (q ⁻¹ᵁ W.toOpens) hle s₂))
      n4).trans ?_)
  refine (happ _ _ _).trans ?_
  refine (congrArg (Scheme.Modules.Hom.app L.pullbackIso.hom (q ⁻¹ᵁ W.toOpens))
    ((Scheme.Hom.pullbackSectionsLE_naturality a _ _ _ hle oX.hom s₂).trans
      (congrArg (a.pullbackSectionsLE E W.toOpens (q ⁻¹ᵁ W.toOpens) hle) hs₂))).trans ?_
  refine key.trans ?_
  refine Eq.trans ?_ (Scheme.Modules.Hom.app_smul oQ.hom c _).symm
  refine congrArg (c • ·) ?_
  exact ((congrArg (q.pullbackSections E W.toOpens) hs₂).symm.trans
    (Scheme.Hom.pullbackSections_naturality q _ _ oX.hom s₂).symm).trans
    ((congrArg (fun f => Scheme.Modules.Hom.app f (q ⁻¹ᵁ W.toOpens)
      (q.pullbackSections _ W.toOpens s₂)) n3).symm.trans (happ _ _ _))

/-- A homogeneous section of the symmetric algebra of a linearized quasi-coherent sheaf
satisfying the character equation of weight `b` is, in the symmetric algebra of the sections,
a combination of degree-`d` monomials in weight summand sections of total weight `b`. -/
@[blueprint "symmetric_coordinate_weight_mem_monomial_span"]
theorem symmetricCoordinateWeight_mem_weightMonomialSpan {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (W : X.AffineZariskiSite) (d : ℕ) (b : ℤ)
    (t : Γ((((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X d), W.toOpens))
    (ht : t ∈ symmetricCoordinateWeight p ⟨E, inferInstance⟩ L W.toOpens d
      (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ b)) :
    (gradedSymmetricAlgebraSectionsEquiv ⟨E, inferInstance⟩ W.property).symm
        (DirectSum.of _ d t) ∈
      weightMonomialSpan p E L haq Wd W d b := by
  set t₁ : SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens) :=
    (gradedSymmetricAlgebraSectionsEquiv ⟨E, inferInstance⟩ W.property).symm
      (DirectSum.of _ d t) with ht₁def
  have hhom : t₁ ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, W.toOpens)
      Γ(E, W.toOpens) d := by
    rw [ht₁def, gradedSymmetricAlgebraSectionsEquiv_symm_of]
    exact Subtype.property _
  letI : X.Over (S[R]) := ⟨p⟩
  letI : ∀ U : X.Opens, Module R (E.val.obj (op U)) := fun U ↦
    letI : Module Γ(X, U) (E.val.obj (op U)) := (E.val.obj (op U)).isModule
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U)).hom
  letI : SMulCommClass R Γ(X, W.toOpens)
      ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1))
        ⟨W.toOpens, W.property⟩) :=
    ⟨fun r b m ↦ by
      show (((@Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
          (Opposite.op W.toOpens)).hom r) • (b • m) =
        b • (((( @Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
          (Opposite.op W.toOpens)).hom r) • m)
      rw [← mul_smul, ← mul_smul, mul_comm]⟩
  set a : (G[R] ⊗ Over.mk p).left ⟶ X :=
    (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) with hadef
  set q : (G[R] ⊗ Over.mk p).left ⟶ X :=
    (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)) with hqdef
  set π : (G[R] ⊗ Over.mk p).left ⟶ (G[R]).left :=
    (Over.forget (S[R])).map (fst (G[R]) (Over.mk p)) with hπdef
  set hG : (G[R]).left = Spec (CommRingCat.of
      (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))) :=
    TauCeti.DiagonalizableGroup.groupScheme_X_left R
      (TauCeti.SplitTorus.characterGroup (Fin 1)) with hGdef
  obtain ⟨ρ0, κ0, hρB0, hρincl0, hκ10, hκ20⟩ :=
    exists_symmetricWeightCoaction_data p E L haq Wd W
  letI : Algebra R Γ(X, W.toOpens) :=
    RingHom.toAlgebra ((X.baseRingToStructurePresheaf R).app (op W.toOpens)).hom
  letI : Module R Γ(E, W.toOpens) :=
    Module.compHom _ ((@Scheme.baseRingToStructurePresheaf R _ X { hom := p }).app
      (op W.toOpens)).hom
  letI : IsScalarTower R Γ(X, W.toOpens) Γ(E, W.toOpens) :=
    ⟨fun r b m ↦ by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_smul]
      rfl⟩
  letI : SMulCommClass R Γ(X, W.toOpens) Γ(E, W.toOpens) :=
    ⟨fun r b m ↦ smul_comm (algebraMap R Γ(X, W.toOpens) r) b m⟩
  letI : Module R Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens) :=
    letI : Module Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens)
        Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens) :=
      (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ W.toOpens))).isModule
    Module.compHom _
      (((G[R] ⊗ Over.mk p).left.baseRingToStructurePresheaf R).app
        (op (q ⁻¹ᵁ W.toOpens))).hom
  let ρ : Γ(E, W.toOpens) →ₗ[R] Γ(E, W.toOpens) ⊗[R]
      MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)) := ρ0
  have hρB : ∀ (b : Γ(X, W.toOpens)) (m : Γ(E, W.toOpens)), ρ (b • m) = b • ρ m := hρB0
  have hρincl : ∀ (b : ℤ) (s : Γ((Wd.summand b).toSheafOfModules, W.toOpens)),
      ρ (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens s) =
        Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens s ⊗ₜ[R]
          MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) (1 : R) :=
    fun b s ↦ hρincl0 b s
  let κ : (Γ(E, W.toOpens) ⊗[R]
      MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))) ≃ₗ[R]
      Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens) := κ0
  have hκ1 : ∀ (s : Γ(E, W.toOpens))
      (z : MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))),
      κ (s ⊗ₜ[R] z) =
        (((G[R] ⊗ Over.mk p).left).presheaf.map ((q ⁻¹ᵁ W.toOpens).leTop.op)
          (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of
            (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv z))) •
          (q.pullbackSections E W.toOpens s) := fun s z => hκ10 s z
  have hκ2 : ∀ s : Γ(E, W.toOpens),
      κ (ρ s) =
        L.pullbackIso.hom.app (q ⁻¹ᵁ W.toOpens)
          ((((Scheme.Modules.pullbackCongr haq).inv.app E).app (q ⁻¹ᵁ W.toOpens))
            (q.pullbackSections E W.toOpens s)) := fun s => hκ20 s
  have hWq : IsAffineOpen (q ⁻¹ᵁ W.toOpens) := isAffineOpen_snd_preimage p W
  haveI : ∀ {P : Scheme} (g : P ⟶ X), SheafOfModules.IsQuasicoherent
      ((Scheme.Modules.pullback g).obj E) :=
    fun {P} g => AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback g E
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
  set ψM := q.pullbackSections E W.toOpens with hψMdef
  set lamM :=
    (((Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W.toOpens)).map L.pullbackIso.hom).hom).comp
      ((((Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W.toOpens)).map
        ((Scheme.Modules.pullbackCongr haq).inv.app E)).hom).comp ψM) with hlamMdef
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
  set c : Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens) :=
    ((G[R] ⊗ Over.mk p).left).presheaf.map ((q ⁻¹ᵁ W.toOpens).leTop.op)
      (π.appTop (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ b)) with hcdef
  set χmono : MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)) :=
    MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b))
      (1 : R) with hχdef
  have hec : e c = 1 ⊗ₜ[R] χmono := by
    apply eΓ.injective
    calc eΓ (e c) = c := heΓe c
      _ = ((G[R] ⊗ Over.mk p).left).presheaf.map ((q ⁻¹ᵁ W.toOpens).leTop.op)
            (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
              χmono)) := by
          rw [hcdef, rankOneTorusCharacterOnOpen_id_top]
      _ = eΓ (1 ⊗ₜ[R] χmono) := (heΓH χmono).symm
  have hStep2 : SymmetricAlgebra.mapₛₗ lamM t₁ =
      c • SymmetricAlgebra.mapₛₗ ψM t₁ :=
    mapₛₗ_eq_smul_of_gradedCharacterEquation E W a q haq hWq
      L.pullbackIso.hom d c t
      ((mem_symmetricCoordinateWeight_iff p ⟨E, inferInstance⟩ L W.toOpens d
        (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ b) t).mp ht)
      lamM (fun _ => rfl)
  have hlam : J (SymmetricAlgebra.mapₛₗ lamM t₁) = symmetricWeightCoaction ρ hρB t₁ :=
    symmetricAlgebraRetraction_mapₛₗ_eq_symmetricWeightCoaction e κ hκJ hAlg lamM heσ ρ hρB
      hlamMκ t₁
  have hpsi : J (SymmetricAlgebra.mapₛₗ ψM t₁) = t₁ ⊗ₜ[R] 1 :=
    symmetricAlgebraRetraction_mapₛₗ_eq_tmul_one e κ hκJ hAlg ψM heσ hψMκ t₁
  have hcoact : symmetricWeightCoaction ρ hρB t₁ = t₁ ⊗ₜ[R] χmono := by
    rw [← hlam, hStep2, Algebra.smul_def, map_mul, hpsi, hJdef,
      symmetricAlgebraRetraction_algebraMap, hec, tensorToSymmetricAlgHom_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, map_one, one_mul, mul_one]
  letI : Algebra R (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)) :=
    Algebra.compHom _ (algebraMap R Γ(X, W.toOpens))
  letI : Module R (SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)) := Algebra.toModule
  classical
  obtain ⟨sfin, Tw, hsum, hTwmem, hTwzero⟩ :=
    exists_weightMonomial_decomposition p E L haq Wd W hhom
  have hχinj : Function.Injective
      (fun b : ℤ ↦ Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) := by
    intro a b hab
    have h2 := congrArg Multiplicative.toAdd hab
    simp only [toAdd_ofAdd] at h2
    have h3 := Finsupp.ext_iff.mp h2 0
    simpa using h3
  have hTw0 : ∀ w : ℤ, w ≠ b → Tw w = 0 := by
    intro w hw
    set P := LinearMap.tensorComponent (M := SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens))
      (TauCeti.Comodule.monoidCoeff R (TauCeti.SplitTorus.characterGroup (Fin 1))
        (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) w))) with hP
    have hcoeff : ∀ u : ℤ, TauCeti.Comodule.monoidCoeff R
          (TauCeti.SplitTorus.characterGroup (Fin 1))
          (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) w))
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) u)) (1 : R)) =
        if u = w then 1 else 0 := by
      intro u
      have h1 := TauCeti.Comodule.monoidCoeff_apply R
        (TauCeti.SplitTorus.characterGroup (Fin 1))
        (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) w))
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) u)) (1 : R))
      rw [h1]
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hu : u = w
      · subst hu
        rw [if_pos rfl]
        exact Finsupp.single_eq_same
      · rw [if_neg hu]
        exact Finsupp.single_eq_of_ne ((hχinj.ne_iff).mpr (Ne.symm hu))
    have hPs : ∀ (x : SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens)) (u : ℤ),
        P (x ⊗ₜ[R] MonoidAlgebra.single
          (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) u)) (1 : R)) =
        if u = w then x else 0 := by
      intro x u
      refine (LinearMap.tensorComponent_tmul _ _ _).trans ?_
      refine (congrArg (fun z : R => z • x) (hcoeff u)).trans ?_
      by_cases hu : u = w
      · rw [if_pos hu, if_pos hu]
        exact one_smul R x
      · rw [if_neg hu, if_neg hu]
        exact zero_smul R x
    have heig : ∀ u : ℤ, symmetricWeightCoaction ρ hρB (Tw u) =
        Tw u ⊗ₜ[R] MonoidAlgebra.single
          (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) u)) (1 : R) :=
      fun u ↦ symmetricWeightCoaction_eq_tmul_of_mem_weightMonomialSpan p E L haq Wd W ρ
        hρB hρincl (hTwmem u)
    have h1 : symmetricWeightCoaction ρ hρB t₁ =
        ∑ u ∈ sfin, Tw u ⊗ₜ[R] MonoidAlgebra.single
          (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) u)) (1 : R) :=
      (congrArg (symmetricWeightCoaction ρ hρB) hsum).trans
        ((map_sum _ _ _).trans (Finset.sum_congr rfl (fun u _ => heig u)))
    have hL : P (symmetricWeightCoaction ρ hρB t₁) = Tw w := by
      refine (congrArg P h1).trans ((map_sum P _ _).trans
        ((Finset.sum_congr rfl (fun u _ => hPs (Tw u) u)).trans ?_))
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · exact (hTwzero w h).symm
    have hR : P (symmetricWeightCoaction ρ hρB t₁) = 0 := by
      refine (congrArg P hcoact).trans ((hPs t₁ b).trans (if_neg (Ne.symm hw)))
    exact hL.symm.trans hR
  have ht₁ : t₁ = Tw b := by
    rw [hsum]
    refine Finset.sum_eq_single b (fun u _ hu => hTw0 u hu) (fun h => hTwzero b h)
  rw [ht₁]
  exact hTwmem b

end HodgeAtoms
