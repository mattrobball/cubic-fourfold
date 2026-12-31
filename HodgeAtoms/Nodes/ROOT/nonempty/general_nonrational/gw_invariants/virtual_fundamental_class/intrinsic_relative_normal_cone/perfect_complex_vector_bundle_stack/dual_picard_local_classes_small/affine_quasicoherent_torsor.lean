module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Sites.AbelianSheafToGrpSheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.PullbackSections
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.CategoryTheory.Sites.CoverPreserving
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import StacksFrontier.AlgebraicGeometry.Topologies.CechVanishingStandardCovering
import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsors.SectionFromCechVanishing
import StacksFrontier.AlgebraicGeometry.Morphisms.FppfSourceLocality

/-! # Torsors under quasi-coherent modules over affine schemes have sections -/

public section

universe w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- Naturality of a map out of the universe lift of an abelian presheaf,
evaluated on sections. -/
theorem naturality_uliftUp_apply {C : Type*} [Category* C]
    (Θ : C ⥤ AddCommGrpCat.{0}) (G : C ⥤ AddCommGrpCat.{w})
    (α : Θ ⋙ AddCommGrpCat.uliftFunctor.{w, 0} ⟶ G) {U U' : C} (k : U ⟶ U') (θ : Θ.obj U) :
    α.app U' (ULift.up (Θ.map k θ)) = G.map k (α.app U (ULift.up θ)) :=
  NatTrans.naturality_apply α k (ULift.up θ)

/-- On an affine scheme, a sheaf for the fppf topology on which the sections of
a quasi-coherent module act simply transitively, and which has sections locally,
has a section over the whole scheme. -/
theorem exists_section_of_quasicoherent_action {V : Scheme.{0}} [IsAffine V]
    (M : V.Modules) [M.IsQuasicoherent] (F : (Over V)ᵒᵖ ⥤ Type w)
    (hF : Presheaf.IsSheaf (Scheme.fppfTopology.over V) F)
    (a : ∀ U : (Over V)ᵒᵖ,
      (Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M).obj U → F.obj U → F.obj U)
    (a_zero : ∀ U s, a U 0 s = s)
    (a_add : ∀ U θ θ' s, a U (θ + θ') s = a U θ (a U θ' s))
    (a_bij : ∀ U s, Function.Bijective fun θ => a U θ s)
    (a_nat : ∀ (U U' : (Over V)ᵒᵖ) (k : U ⟶ U') θ s,
      F.map k (a U θ s) =
        a U' ((Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M).map k θ) (F.map k s))
    (R : Sieve (Over.mk (𝟙 V))) (hR : R ∈ (Scheme.fppfTopology.over V) (Over.mk (𝟙 V)))
    (hRsec : ∀ (Z : Over V) (g : Z ⟶ Over.mk (𝟙 V)), R g → Nonempty (F.obj (op Z))) :
    Nonempty (F.obj (op (Over.mk (𝟙 V)))) := by
  let W₀ : Over V := Over.mk (𝟙 V)
  have hV : Sieve.overEquiv W₀ R ∈ Scheme.fppfPrecoverage.toGrothendieck V :=
    (GrothendieckTopology.mem_over_iff _ _).1 hR
  obtain ⟨R', hR', hle⟩ :=
    (Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition
      (J := Scheme.fppfPrecoverage)).1 hV
  obtain ⟨(𝒰 : Scheme.Cover Scheme.fppfPrecoverage V), rfl⟩ :=
    (Precoverage.mem_iff_exists_zeroHypercover).1 hR'
  obtain ⟨𝒱, ref, hfin, -⟩ := Stacks.AlgebraicGeometry.exists_finite_affine_fppf_refinement 𝒰
  let E : PreZeroHypercover.{0} W₀ :=
    { I₀ := 𝒱.I₀
      X := fun j => Over.mk (𝒱.f j ≫ W₀.hom)
      f := fun j => Over.homMk (𝒱.f j) rfl }
  have hER : ∀ j, R (E.f j) := by
    intro j
    have h1 : (Sieve.overEquiv W₀ R) (𝒱.f j) := by
      have h0 : ref.h₀ j ≫ 𝒰.f (ref.s₀ j) = 𝒱.f j := ref.w₀ j
      rw [← h0]
      exact Sieve.downward_closed _ (hle _ _ (Presieve.ofArrows.mk (ref.s₀ j))) (ref.h₀ j)
    rw [Sieve.overEquiv_iff] at h1
    exact h1
  have hEtop : Sieve.ofArrows E.X E.f ∈ (Scheme.fppfTopology.over V) W₀ := by
    rw [GrothendieckTopology.mem_over_iff]
    refine GrothendieckTopology.superset_covering _ ?_
      (Precoverage.generate_mem_toGrothendieck 𝒱.cover.mem₀)
    rintro Z g ⟨Z', k, f, ⟨j⟩, rfl⟩
    rw [Sieve.overEquiv_iff]
    refine ⟨E.X j, Over.homMk k ?_, E.f j, Presieve.ofArrows.mk j, by ext; rfl⟩
    exact (Category.assoc k (𝒱.f j) W₀.hom).symm
  have hFE : (Presieve.ofArrows E.X E.f).IsSheafFor F := by
    rw [Presieve.isSheafFor_iff_generate]
    exact ((isSheaf_iff_isSheaf_of_type _ _).1 hF) _ hEtop
  haveI : IsAffine W₀.left := ‹IsAffine V›
  have hstd : Stacks.AlgebraicGeometry.IsStandardCovering .fppf (T := W₀.left)
      (fun j => (E.X j).left) (fun j => (E.f j).left) := by
    refine ⟨hfin, fun j => ?_, ?_, fun j => ?_⟩
    · change IsAffine (Spec (𝒱.X j))
      infer_instance
    · change (⋃ j, Set.range (𝒱.f j)) = Set.univ
      rw [Set.eq_univ_iff_forall]
      intro x
      obtain ⟨y, hy⟩ := 𝒱.covers x
      exact Set.mem_iUnion.2 ⟨𝒱.idx x, y, hy⟩
    · have h := 𝒱.map_prop j
      change Flat (𝒱.f j) ∧ Stacks.AlgebraicGeometry.FinitePresentation (𝒱.f j)
      exact ⟨h.1, h.2, inferInstance, inferInstance⟩
  have hH : Subsingleton (Stacks.CechSite.cechH1 E
      (Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M)) := by
    have hz := Stacks.AlgebraicGeometry.isZero_cechCohomology_succ_quasiCoherentPresheaf
      W₀ .fppf M E hstd 1 Nat.one_pos
    rw [Stacks.CechSite.subsingleton_cechH1_iff]
    exact (Stacks.CechSite.subsingleton_cechCohomologyOne_iff E _).1
      (AddCommGrpCat.subsingleton_of_isZero hz)
  letI act : ∀ U : (Over V)ᵒᵖ,
      AddAction ((Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M).obj U) (F.obj U) :=
    fun U =>
    { vadd := a U
      zero_vadd := a_zero U
      add_vadd := a_add U }
  exact Stacks.CechSite.nonempty_of_subsingleton_cechH1 E
    (Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M) F
    hFE a_bij (fun k θ s => a_nat _ _ k θ s) (fun j => hRsec _ _ (hER j)) hH

/-- A torsor under an abelian sheaf, on a site equivalent to the fppf site of
schemes over an affine scheme, has sections if the sheaf is the sheaf of
sections of a quasi-coherent module. -/
theorem exists_torsor_section_of_quasicoherent {D : Type*} [Category* D]
    {K : GrothendieckTopology D} {A : Sheaf K AddCommGrpCat.{w}}
    (P : Sheaf.Torsor ((CategoryTheory.abelianSheafToGrpSheaf K).obj A))
    {V : Scheme.{0}} [IsAffine V] (e : D ≌ Over V)
    (hcov : ∀ (W : D) (R : Sieve W), R ∈ K W ↔
      R.functorPushforward e.functor ∈ (Scheme.fppfTopology.over V) (e.functor.obj W))
    (M : V.Modules) [M.IsQuasicoherent]
    (α : Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M ⋙
      AddCommGrpCat.uliftFunctor.{w, 0} ≅ e.inverse.op ⋙ A.obj)
    (t : D) : Nonempty (P.sheaf.obj.obj (op t)) := by
  have hinv : ∀ (U : Over V) (R : Sieve U), R ∈ (Scheme.fppfTopology.over V) U →
      R.functorPushforward e.inverse ∈ K (e.inverse.obj U) := by
    intro U R hR
    rw [hcov]
    refine GrothendieckTopology.superset_covering _ ?_
      (GrothendieckTopology.pullback_stable _ (e.counitIso.hom.app U) hR)
    intro Z g hg
    refine ⟨e.inverse.obj Z, e.inverse.map (g ≫ e.counitIso.hom.app U),
      e.counitIso.inv.app Z, ?_, ?_⟩
    · exact ⟨Z, g ≫ e.counitIso.hom.app U, 𝟙 _, hg, (Category.id_comp _).symm⟩
    · simp [Equivalence.fun_inv_map]
  let W₀ : Over V := Over.mk (𝟙 V)
  have h0 := P.coversTop (e.inverse.obj W₀)
  let R : Sieve W₀ := Sieve.pullback (e.counitIso.inv.app W₀)
    (Sieve.functorPushforward e.functor (Sieve.ofObjects
      (fun U : {U : D // Nonempty (P.sheaf.obj.obj (op U))} => U.val) (e.inverse.obj W₀)))
  have hR : R ∈ (Scheme.fppfTopology.over V) W₀ :=
    GrothendieckTopology.pullback_stable _ _ ((hcov _ _).1 h0)
  have hRsec : ∀ (Z : Over V) (g : Z ⟶ W₀), R g →
      Nonempty (P.sheaf.obj.obj (op (e.inverse.obj Z))) := by
    intro Z g hg
    obtain ⟨X, f, h, ⟨i, ⟨k⟩⟩, -⟩ := hg
    obtain ⟨p⟩ := i.2
    exact ⟨P.sheaf.obj.map ((e.inverse.map h ≫ e.unitIso.inv.app X) ≫ k).op p⟩
  have hsheaf : Presheaf.IsSheaf (Scheme.fppfTopology.over V) (e.inverse.op ⋙ P.sheaf.obj) := by
    haveI : e.inverse.IsContinuous (Scheme.fppfTopology.over V) K :=
      Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat K e.inverse)
        ⟨fun hS => hinv _ _ hS⟩
    exact Functor.op_comp_isSheaf e.inverse _ _ P.sheaf
  let φ : ∀ U : (Over V)ᵒᵖ,
      (Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M).obj U →
        A.obj.obj (op (e.inverse.obj U.unop)) :=
    fun U θ => α.hom.app U (ULift.up θ)
  have φ_bij : ∀ U, Function.Bijective (φ U) := fun U =>
    (ConcreteCategory.bijective_of_isIso (α.hom.app U)).comp Equiv.ulift.symm.bijective
  have φ_add : ∀ U θ θ', φ U (θ + θ') = φ U θ + φ U θ' := fun U θ θ' =>
    map_add (α.hom.app U).hom (ULift.up θ) (ULift.up θ')
  have φ_zero : ∀ U, φ U 0 = 0 := fun U => map_zero (α.hom.app U).hom
  have φ_nat : ∀ (U U' : (Over V)ᵒᵖ) (k : U ⟶ U')
      (θ : (Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M).obj U),
      φ U' ((Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M).map k θ) =
        A.obj.map (e.inverse.map k.unop).op (φ U θ) :=
    fun U U' k θ => naturality_uliftUp_apply _ _ α.hom k θ
  obtain ⟨s⟩ : Nonempty ((e.inverse.op ⋙ P.sheaf.obj).obj (op W₀)) := by
    refine exists_section_of_quasicoherent_action M (e.inverse.op ⋙ P.sheaf.obj) hsheaf
      (fun U θ (s : P.sheaf.obj.obj (op (e.inverse.obj U.unop))) =>
        (abelianSheafToGrpSheafObjEquiv A _ (Multiplicative.ofAdd (φ U θ)) • s :
          P.sheaf.obj.obj (op (e.inverse.obj U.unop)))) ?_ ?_ ?_ ?_ R hR hRsec
    · intro U (s : P.sheaf.obj.obj (op (e.inverse.obj U.unop)))
      change abelianSheafToGrpSheafObjEquiv A _ (Multiplicative.ofAdd (φ U 0)) • s = s
      rw [φ_zero, ofAdd_zero, map_one, one_smul]
    · intro U θ θ' (s : P.sheaf.obj.obj (op (e.inverse.obj U.unop)))
      change abelianSheafToGrpSheafObjEquiv A _ (Multiplicative.ofAdd (φ U (θ + θ'))) • s =
        abelianSheafToGrpSheafObjEquiv A _ (Multiplicative.ofAdd (φ U θ)) •
          abelianSheafToGrpSheafObjEquiv A _ (Multiplicative.ofAdd (φ U θ')) • s
      rw [φ_add, ofAdd_add, map_mul, mul_smul]
    · intro U (s : P.sheaf.obj.obj (op (e.inverse.obj U.unop)))
      have hg : Function.Bijective
          fun g : ((CategoryTheory.abelianSheafToGrpSheaf K).obj A).obj.obj
            (op (e.inverse.obj U.unop)) => g • s :=
        ⟨P.smul_left_injective s, fun q => MulAction.exists_smul_eq _ s q⟩
      exact hg.comp ((abelianSheafToGrpSheafObjEquiv A _).bijective.comp
        (Multiplicative.ofAdd.bijective.comp (φ_bij U)))
    · intro U U' k θ (s : P.sheaf.obj.obj (op (e.inverse.obj U.unop)))
      change P.sheaf.obj.map (e.inverse.map k.unop).op
          (abelianSheafToGrpSheafObjEquiv A _ (Multiplicative.ofAdd (φ U θ)) • s) =
        abelianSheafToGrpSheafObjEquiv A _ (Multiplicative.ofAdd
            (φ U' ((Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M).map k θ))) •
          P.sheaf.obj.map (e.inverse.map k.unop).op s
      rw [P.map_smul, abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv, φ_nat,
        toAdd_ofAdd]
  exact ⟨P.sheaf.obj.map (e.unitIso.hom.app t ≫
    e.inverse.map (Over.mkIdTerminal.from (e.functor.obj t))).op s⟩

/-- The pulled-back sections of a quasi-coherent module on schemes over `V` form the presheaf of
abelian groups underlying the presheaf of modules on the big site. -/
theorem nonempty_quasiCoherentPresheafFunctor_iso {V : Scheme.{0}} (M : V.Modules)
    [M.IsQuasicoherent] :
    Nonempty (Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M ≅
      (PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V).obj).obj M.bigPresheaf) :=
  ⟨NatIso.ofComponents (fun U => Iso.refl _) (fun {U U'} g => by
      ext s
      change Stacks.AlgebraicGeometry.pullbackSectionsMap M g.unop s =
        Scheme.Modules.bigSectionsRestrict M g.unop s
      refine Eq.trans ?_ (Scheme.Modules.bigSectionsRestrict_apply M g.unop s).symm
      have h1 : ∀ h : (⊤ : U'.unop.left.Opens) = g.unop.left ⁻¹ᵁ ⊤,
          eqToHom h = 𝟙 (⊤ : U'.unop.left.Opens) := fun _ => Subsingleton.elim _ _
      change (((Scheme.Modules.pullback U'.unop.hom).obj M).presheaf.map
        (eqToHom (show (⊤ : U'.unop.left.Opens) = g.unop.left ⁻¹ᵁ ⊤ from rfl)).op) _ = _
      erw [h1, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply,
        Scheme.Hom.pullbackSections_apply, Scheme.Modules.Hom.comp_app]
      exact AddCommGrpCat.comp_apply _ _ _)⟩

end HodgeAtoms
