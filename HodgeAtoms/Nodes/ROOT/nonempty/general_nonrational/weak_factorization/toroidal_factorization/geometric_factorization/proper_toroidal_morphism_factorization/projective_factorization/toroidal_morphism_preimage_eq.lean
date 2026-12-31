module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Scheme
import TauCeti.AlgebraicGeometry.GroupAction.ClosedOrbit
import StacksFrontier.AlgebraicGeometry.Variety.ImageDimension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic
import StacksFrontier.AlgebraicGeometry.Scheme.ResidueFieldEvaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.birational_dimension
import HodgeAtoms.Nodes.def.chow.etaleAt_pullback_snd_residue_finiteSeparable

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonObj

namespace HodgeAtoms

/-- A toroidal morphism between complete nonsingular varieties over `ℂ` restricts to the
preimage of the target open: the source open is exactly the inverse image of the target
open. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.toroidal_morphism_preimage_eq"]
theorem toroidalMorphism_preimage_eq
    {W₁ W₂ : Over (Spec (CommRingCat.of ℂ))}
    [AlgebraicGeometry.IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
    [AlgebraicGeometry.IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]
    (U₁ : W₁.left.Opens) (U₂ : W₂.left.Opens) (f : W₁ ⟶ W₂)
    (hf : IsToroidalMorphism U₁ U₂ f) :
    U₁ = f.left ⁻¹ᵁ U₂ := by
  haveI : JacobsonSpace W₁.left := LocallyOfFiniteType.jacobsonSpace W₁.hom
  obtain ⟨i₀, -, -, hpair⟩ := hf.2.2.2
  have hclosed : ∀ p : W₁.left, IsClosed ({p} : Set W₁.left) →
      (p ∈ U₁ ↔ f.left.base p ∈ U₂) := by
    intro p hpclosed
    haveI : IsProper f.left := hf.2.2.1
    have hqclosed : IsClosed ({f.left.base p} : Set W₂.left) := by
      have hcm : IsClosedMap ⇑f.left := Scheme.Hom.isClosedMap f.left
      have himg := hcm {p} hpclosed
      rwa [Set.image_singleton] at himg
    obtain ⟨c_q, c_p, τ, fr, hVeq, hιeq, hτtor, hηeq, hpull⟩ :=
      hpair (f.left.base p) hqclosed p hpclosed rfl
    set xp : c_p.chart.V.toScheme := ⟨p, c_p.chart.p_mem_V⟩ with hxp
    set xq : c_q.chart.V.toScheme := ⟨f.left.base p, c_q.chart.p_mem_V⟩ with hxq
    have hfr1 : f.left.base p = (fr xp).val := by
      have h := congrFun (congrArg (fun k => k.base) hιeq) xp
      exact h
    have hfr : fr xp = xq := Subtype.ext hfr1.symm
    have hη : τ.left.base (c_p.chart.eta.base xp) = c_q.chart.eta.base xq := by
      have h := congrFun (congrArg (fun k => k.base) hηeq) xp
      simp only [Scheme.Hom.comp_apply] at h
      rwa [hfr] at h
    have hrange_gen : ∀ X : HodgeAtoms.ToricVarietyOver (Spec (CommRingCat.of ℂ)),
        Set.range X.embedding.left.base =
          Set.range X.toComplex.embedding.left.base := by
      intro X
      have key : ∀ (e : (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X ≅
            (HodgeAtoms.splitTorusOver (Spec (CommRingCat.of ℂ))
              (ULift (Fin X.rank))).X),
          X.toComplex.embedding = e.hom ≫ X.embedding →
          Set.range X.embedding.left.base =
            Set.range X.toComplex.embedding.left.base := by
        intro e he
        have hsurj : Function.Surjective e.hom.left.base := by
          intro y
          refine ⟨e.inv.left.base y, ?_⟩
          have h : e.inv.left ≫ e.hom.left = 𝟙 _ := by simp
          exact congrFun (congrArg (fun k => k.base) h) y
        have hcomp : (e.hom.left ≫ X.embedding.left).base =
            X.embedding.left.base ∘ e.hom.left.base :=
          funext fun x => Scheme.Hom.comp_apply _ _ _
        rw [he, Over.comp_left]
        have step1 : Set.range X.embedding.left.base =
            Set.range (X.embedding.left.base ∘ e.hom.left.base) := by
          rw [Set.range_comp, Set.range_eq_univ.2 hsurj, Set.image_univ]
        exact step1.trans (congrArg Set.range hcomp.symm)
      exact key _ rfl
    constructor
    · intro hp
      have hxpt : c_p.chart.eta.base xp ∈
          Set.range c_p.chart.X.embedding.left.base :=
        (c_p.torus_preimage xp).1 hp
      rw [hrange_gen c_p.chart.X] at hxpt
      obtain ⟨t, ht⟩ := hxpt
      obtain ⟨g, hg1, -⟩ := hτtor
      have hpt : τ.left.base (c_p.chart.X.toComplex.embedding.left.base t) =
          c_q.chart.X.toComplex.embedding.left.base
            (((Grp.forget (Over (Spec (CommRingCat.of ℂ)))).map g).left.base t) := by
        have h := congrFun (congrArg (fun k => k.left.base) hg1) t
        exact h
      have hτmem : τ.left.base (c_p.chart.eta.base xp) ∈
          Set.range c_q.chart.X.toComplex.embedding.left.base := by
        rw [← ht, hpt]
        exact ⟨_, rfl⟩
      rw [hη, ← hrange_gen c_q.chart.X] at hτmem
      exact (c_q.torus_preimage xq).2 hτmem
    · intro hq
      by_contra hpnot
      letI : CategoryTheory.ModObj
          (TauCeti.SplitTorus.groupScheme ℂ (Fin c_p.chart.X.toComplex.rank)).X
          c_p.chart.X.toComplex.X := c_p.chart.X.toComplex.action
      letI : CategoryTheory.ModObj
          (TauCeti.SplitTorus.groupScheme ℂ (Fin c_q.chart.X.toComplex.rank)).X
          c_q.chart.X.toComplex.X := c_q.chart.X.toComplex.action
      letI : CategoryTheory.ModObj
          (TauCeti.SplitTorus.groupScheme ℂ (Fin c_q.chart.X.toComplex.rank)).X
          c_q.chart.X.X := c_q.chart.X.toComplex.action
      letI : CategoryTheory.ModObj
          (TauCeti.SplitTorus.groupScheme ℂ (Fin c_p.chart.X.toComplex.rank)).X
          c_p.chart.X.X := c_p.chart.X.toComplex.action
      haveI : LocallyOfFiniteType c_p.chart.X.toComplex.X.hom :=
        c_p.chart.X.toComplex.locallyOfFiniteType
      haveI : LocallyOfFiniteType c_q.chart.X.toComplex.X.hom :=
        c_q.chart.X.toComplex.locallyOfFiniteType
      haveI : LocallyOfFiniteType c_p.chart.X.X.hom :=
        c_p.chart.X.toComplex.locallyOfFiniteType
      haveI : LocallyOfFiniteType c_q.chart.X.X.hom :=
        c_q.chart.X.toComplex.locallyOfFiniteType
      haveI : QuasiCompact c_p.chart.X.toComplex.X.hom :=
        c_p.chart.X.toComplex.quasiCompact
      haveI : QuasiCompact c_q.chart.X.toComplex.X.hom :=
        c_q.chart.X.toComplex.quasiCompact
      haveI : CompactSpace c_p.chart.X.toComplex.X.left :=
        AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace
          c_p.chart.X.toComplex.X.hom
      haveI : CompactSpace c_q.chart.X.toComplex.X.left :=
        AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace
          c_q.chart.X.toComplex.X.hom
      -- The chart point of `p` as a rational point of the toric variety `XpC`.
      have hyC_exists : ∃ yC : CategoryTheory.MonoidalCategoryStruct.tensorUnit (Over (Spec (CommRingCat.of ℂ))) ⟶
          c_p.chart.X.toComplex.X,
          ∀ a, yC.left a = c_p.chart.eta.base xp := by
        have hxpclosed : xp ∈ closedPoints c_p.chart.V.toScheme := by
          have h2 : ({xp} : Set c_p.chart.V.toScheme) =
              Subtype.val ⁻¹' ({p} : Set W₁.left) := by
            ext x
            constructor
            · intro hx
              rw [Set.mem_singleton_iff] at hx
              subst hx
              exact rfl
            · intro hx
              rw [Set.mem_singleton_iff]
              exact Subtype.ext hx
          have hclosed : IsClosed ({xp} : Set c_p.chart.V.toScheme) := by
            rw [h2]
            exact hpclosed.preimage continuous_subtype_val
          exact hclosed
        set πsub := (AlgebraicGeometry.pointEquivClosedPoint
          (c_p.chart.V.ι ≫ W₁.hom)).symm ⟨xp, hxpclosed⟩ with hπsub
        have hπ : πsub.val.base (IsLocalRing.closedPoint ℂ) = xp := by
          have h := Equiv.apply_symm_apply
            (AlgebraicGeometry.pointEquivClosedPoint (c_p.chart.V.ι ≫ W₁.hom))
            ⟨xp, hxpclosed⟩
          exact Subtype.ext_iff.mp h
        let πOver : CategoryTheory.MonoidalCategoryStruct.tensorUnit
            (Over (Spec (CommRingCat.of ℂ))) ⟶
            Over.mk (c_p.chart.V.ι ≫ W₁.hom) :=
          Over.homMk πsub.val πsub.property
        let etaOver : Over.mk (c_p.chart.V.ι ≫ W₁.hom) ⟶
            c_p.chart.X.toComplex.X :=
          Over.homMk c_p.chart.eta c_p.chart.eta_over_base
        refine ⟨πOver ≫ etaOver, fun a => ?_⟩
        show c_p.chart.eta.base (πsub.val.base a) = c_p.chart.eta.base xp
        haveI : Subsingleton
            ↥(CategoryTheory.MonoidalCategoryStruct.tensorUnit
              (Over (Spec (CommRingCat.of ℂ)))).left :=
          PrimeSpectrum.subsingleton_iff_isField_of_isReduced.2 ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ⟨a⁻¹, mul_inv_cancel₀ ha⟩⟩
        rw [show a = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _]
        exact congrArg _ hπ
      obtain ⟨g, hg1, hg2⟩ := hτtor
      have horbitEmb : ∀ X : HodgeAtoms.ToricVariety,
          letI : CategoryTheory.ModObj
            (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X X.X := X.action
          TauCeti.orbitMap (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X
            (1 ≫ X.embedding) = X.embedding := by
        intro X
        letI : CategoryTheory.ModObj
            (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X X.X := X.action
        show TauCeti.orbitMap (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X
            (1 ≫ X.embedding) = X.embedding
        calc TauCeti.orbitMap (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X
              (1 ≫ X.embedding)
            = 𝟙 _ ≫ TauCeti.orbitMap
                (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X
                (1 ≫ X.embedding) := (Category.id_comp _).symm
          _ = X.embedding := by
              simp [CategoryTheory.Hom.smul_def, ← CategoryTheory.Hom.mul_def,
                X.action_extends_multiplication]
              have hlift : CartesianMonoidalCategory.lift
                    (𝟙 (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X)
                    (1 ≫ X.embedding) =
                  (MonoidalCategory.rightUnitor
                    (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X).inv ≫
                    (CategoryTheory.MonoidalCategory.tensorHom
                      (𝟙 (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X)
                      (1 ≫ X.embedding)) := by
                apply CartesianMonoidalCategory.hom_ext <;> simp
              rw [hlift]
              simp [CategoryTheory.MonoidalCategory.tensorHom_def',
                X.action_extends_multiplication, CategoryTheory.MonObj.mul_one]
              calc (MonoidalCategory.rightUnitor
                      (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X).inv ≫
                    MonoidalCategoryStruct.whiskerLeft
                      (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X
                      CategoryTheory.MonObj.one ≫
                    CategoryTheory.MonObj.mul ≫ X.embedding
                  = (MonoidalCategory.rightUnitor
                      (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X).inv ≫
                      (MonoidalCategoryStruct.whiskerLeft
                        (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X
                        CategoryTheory.MonObj.one ≫
                      CategoryTheory.MonObj.mul) ≫ X.embedding := by
                    simp only [Category.assoc]
                _ = (MonoidalCategory.rightUnitor
                      (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X).inv ≫
                      (MonoidalCategory.rightUnitor
                        (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X).hom ≫
                      X.embedding :=
                    congrArg (fun k => (MonoidalCategory.rightUnitor
                      (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X).inv ≫
                      k ≫ X.embedding) (CategoryTheory.MonObj.mul_one (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X)
                _ = X.embedding := by simp
      have hdim_orbitEmb : ∀ X : HodgeAtoms.ToricVariety,
          letI : CategoryTheory.ModObj
            (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X X.X := X.action
          topologicalKrullDim
            (TauCeti.SchemeAction.orbit
              (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X (1 ≫ X.embedding)) =
            topologicalKrullDim
              (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X.left := by
        intro X
        letI : CategoryTheory.ModObj
            (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X X.X := X.action
        haveI : IsOpenImmersion X.embedding.left := X.embedding_isOpenImmersion
        rw [TauCeti.SchemeAction.orbit_def, horbitEmb X]
        exact TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion
          X.embedding.left
      have hdimX_eq : ∀ X : HodgeAtoms.ToricVariety,
          topologicalKrullDim X.X.left =
            topologicalKrullDim
              (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X.left := by
        intro X
        haveI : AlgebraicGeometry.IsIntegral X.X.left := X.integral
        haveI : LocallyOfFiniteType X.X.hom := X.locallyOfFiniteType
        haveI : IsOpenImmersion X.embedding.left := X.embedding_isOpenImmersion
        haveI : Nonempty
            (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X.left :=
          ⟨(1 : CategoryTheory.MonoidalCategoryStruct.tensorUnit
            (Over (Spec (CommRingCat.of ℂ))) ⟶
            (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X).left.base
            (IsLocalRing.closedPoint ℂ)⟩
        exact (TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
          X.X.hom X.embedding.left.isOpenEmbedding).symm
      -- An étale morphism from an irreducible scheme has range of the same dimension.
      have hrange_etale : ∀ {A B : Scheme} (f : A ⟶ B) [Etale f]
          (sA : A ⟶ Spec (.of ℂ)) (sB : B ⟶ Spec (.of ℂ))
          [LocallyOfFiniteType sA] [LocallyOfFiniteType sB] [CompactSpace B]
          [TopologicalSpace.NoetherianSpace A] [IrreducibleSpace A],
          f ≫ sB = sA →
          topologicalKrullDim (Set.range ⇑f) = topologicalKrullDim A := by
        intro A B f _ sA sB _ _ _ _ _ hf
        haveI : UniversallyOpen f := inferInstance
        have hopen : IsOpen (Set.range ⇑f) :=
          (Scheme.Hom.isOpenMap f).isOpen_range
        apply le_antisymm
        · refine (Stacks.topologicalKrullDim_le_of_subset subset_closure).trans ?_
          exact Stacks.AlgebraicGeometry.topologicalKrullDim_closure_range_le
            ℂ f sA sB hf
        · set ξ := genericPoint A with hξdef
          have hξ : IsGenericPoint ξ Set.univ := genericPoint_spec A
          letI : Algebra ℂ (B.residueField (f.base ξ)) :=
            ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ sB.appTop ≫
              B.Γevaluation _).hom.toAlgebra
          letI : Algebra ℂ (A.residueField ξ) :=
            ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ sA.appTop ≫
              A.Γevaluation ξ).hom.toAlgebra
          have hdimξ : topologicalKrullDim (closure ({ξ} : Set A)) =
              (Cardinal.toENat (Algebra.trdeg ℂ (A.residueField ξ)) :
                WithBot ℕ∞) :=
            Stacks.AlgebraicGeometry.topologicalKrullDim_closure_singleton_eq_trdeg
              ℂ A sA ξ
          have hdimfξ : topologicalKrullDim (closure ({f.base ξ} : Set B)) =
              (Cardinal.toENat
                (Algebra.trdeg ℂ (B.residueField (f.base ξ))) : WithBot ℕ∞) :=
            Stacks.AlgebraicGeometry.topologicalKrullDim_closure_singleton_eq_trdeg
              ℂ B sB _
          have hclosureξ : closure ({ξ} : Set A) = Set.univ :=
            genericPoint_closure A
          have hclosure_range : closure (Set.range ⇑f) =
              closure ({f.base ξ} : Set B) := by
            have himg := hξ.image f.continuous
            rw [Set.image_univ] at himg
            exact himg.def.symm
          -- The residue field extension at `ξ` is finite separable.
          letI : Algebra (B.residueField (f.base ξ)) (A.residueField ξ) :=
            (f.residueFieldMap ξ).hom.toAlgebra
          let fromK := B.fromSpecResidueField (f.base ξ)
          have hp : (Limits.pullback.fst f fromK)
              ((Limits.pullback.lift (A.fromSpecResidueField ξ)
                (Spec.map (f.residueFieldMap ξ))
                (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f
                  ξ).symm) (IsLocalRing.closedPoint _)) = ξ := by
            have h1 := congrFun (congrArg (fun k => k.base)
              (Limits.pullback.lift_fst (A.fromSpecResidueField ξ)
                (Spec.map (f.residueFieldMap ξ))
                (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f
                  ξ).symm)) (IsLocalRing.closedPoint (A.residueField ξ))
            exact h1.trans (Scheme.fromSpecResidueField_apply _ _)
          have hEt : Etale (Limits.pullback.snd f fromK) := inferInstance
          obtain ⟨hfin, -⟩ :=
            HodgeAtoms.etaleAtPullbackSnd_finiteSeparable_residueField f ξ _ hp
              ((Stacks.AlgebraicGeometry.etale_iff_forall_etaleAt _).mp hEt _)
          haveI : Module.Finite (B.residueField (f.base ξ))
              (A.residueField ξ) := hfin
          haveI : Algebra.IsAlgebraic (B.residueField (f.base ξ))
              (A.residueField ξ) :=
            Algebra.IsAlgebraic.of_finite _ _
          -- The residue-field map as a `ℂ`-algebra map, for the scalar tower.
          have hcommφ : ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ sB.appTop ≫
                B.Γevaluation (f.base ξ)) ≫ f.residueFieldMap ξ =
              (Scheme.ΓSpecIso (.of ℂ)).inv ≫ sA.appTop ≫ A.Γevaluation ξ := by
            rw [← hf, Scheme.Hom.comp_appTop]
            simp only [Category.assoc, Scheme.Γevaluation_naturality]
          let φ : B.residueField (f.base ξ) →ₐ[ℂ] A.residueField ξ :=
            { (f.residueFieldMap ξ).hom with
              commutes' := fun r => ConcreteCategory.congr_hom hcommφ r }
          haveI : IsScalarTower ℂ (B.residueField (f.base ξ))
              (A.residueField ξ) := by
            refine ⟨fun c x y => ?_⟩
            have hφc : algebraMap (B.residueField (f.base ξ))
                (A.residueField ξ)
                (algebraMap ℂ (B.residueField (f.base ξ)) c) =
                algebraMap ℂ (A.residueField ξ) c := φ.commutes c
            simp only [Algebra.smul_def]
            rw [map_mul, hφc]
            exact _root_.mul_assoc _ _ _
          have htrdeg : Algebra.trdeg ℂ (A.residueField ξ) =
              Algebra.trdeg ℂ (B.residueField (f.base ξ)) := by
            have h := trdeg_add_eq (R := ℂ)
              (S := B.residueField (f.base ξ)) (A := A.residueField ξ)
            rw [trdeg_eq_zero (R := B.residueField (f.base ξ))
              (A := A.residueField ξ), add_zero] at h
            exact h.symm
          refine le_of_eq ?_
          calc topologicalKrullDim A
              = topologicalKrullDim (closure ({ξ} : Set A)) := by
                rw [hclosureξ, Stacks.topologicalKrullDim_univ]
            _ = (Cardinal.toENat (Algebra.trdeg ℂ (A.residueField ξ)) :
                  WithBot ℕ∞) := hdimξ
            _ = (Cardinal.toENat
                  (Algebra.trdeg ℂ (B.residueField (f.base ξ))) :
                  WithBot ℕ∞) := by rw [htrdeg]
            _ = topologicalKrullDim (closure ({f.base ξ} : Set B)) :=
                hdimfξ.symm
            _ = topologicalKrullDim (closure (Set.range ⇑f)) := by
                rw [hclosure_range]
            _ = topologicalKrullDim (Set.range ⇑f) :=
                TauCeti.AlgebraicGeometry.topologicalKrullDim_closure_of_isLocallyClosed
                  sB hopen.isLocallyClosed
      have hdimXp_eq_Xq : topologicalKrullDim c_p.chart.X.toComplex.X.left =
          topologicalKrullDim c_q.chart.X.toComplex.X.left := by
        obtain ⟨d, hd1, hd2⟩ : ∃ d : ℕ, topologicalKrullDim W₁.left = d ∧
            topologicalKrullDim W₂.left = d := by
          obtain ⟨i₁, hi₁over, -, -⟩ := hf.2.2.2
          exact birational_dimension W₁.hom W₂.hom ⟨i₁, hi₁over⟩
        have hchartdim : ∀ {W : Over (Spec (CommRingCat.of ℂ))}
            (U : W.left.Opens) (p : W.left)
            [AlgebraicGeometry.IsIntegral W.left] [IsSeparated W.hom]
            [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
            (c : HodgeAtoms.ToroidalChartAtPoint W U p),
            topologicalKrullDim c.chart.X.X.left =
              topologicalKrullDim W.left := by
          intro W U p _ _ _ _ c
          haveI : LocallyOfFiniteType c.chart.X.X.hom :=
            c.chart.X.locallyOfFiniteType
          haveI : QuasiCompact c.chart.X.X.hom := c.chart.X.quasiCompact
          haveI : CompactSpace c.chart.X.X.left :=
            AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace
              c.chart.X.X.hom
          haveI : LocallyOfFiniteType (c.chart.V.ι ≫ W.hom) := inferInstance
          haveI : CompactSpace W.left :=
            AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace W.hom
          haveI : AlgebraicGeometry.IsNoetherian W.left :=
            { __ := LocallyOfFiniteType.isLocallyNoetherian W.hom }
          haveI : TopologicalSpace.NoetherianSpace W.left := inferInstance
          haveI : TopologicalSpace.NoetherianSpace c.chart.V.toScheme :=
            TopologicalSpace.NoetherianSpace.set _
          haveI : IrreducibleSpace c.chart.V.toScheme := by
            have hξV : genericPoint W.left ∈ c.chart.V := by
              by_contra hnot
              have hsub : closure ({genericPoint W.left} : Set W.left) ⊆
                  (c.chart.V : Set W.left)ᶜ :=
                closure_minimal (Set.singleton_subset_iff.mpr hnot)
                  (isClosed_compl_iff.mpr c.chart.V.is_open')
              rw [genericPoint_closure] at hsub
              exact (hsub (Set.mem_univ _)) c.chart.p_mem_V
            have hgen : IsGenericPoint
                (⟨genericPoint W.left, hξV⟩ : c.chart.V.toScheme) Set.univ := by
              rw [isGenericPoint_iff_specializes]
              intro z
              exact iff_of_true
                (Topology.IsInducing.subtypeVal.specializes_iff.mp
                  (genericPoint_specializes z.val)) (Set.mem_univ z)
            exact { toPreirreducibleSpace :=
                      ⟨hgen.isIrreducible.isPreirreducible⟩,
                    toNonempty := ⟨⟨p, c.chart.p_mem_V⟩⟩ }
          haveI : Nonempty c.chart.V.toScheme := ⟨⟨p, c.chart.p_mem_V⟩⟩
          have hEt : Etale c.chart.eta := c.chart.eta_etale
          haveI : Etale c.chart.eta := hEt
          have hopen : IsOpen (Set.range ⇑c.chart.eta) := by
            haveI : UniversallyOpen c.chart.eta := inferInstance
            exact (Scheme.Hom.isOpenMap c.chart.eta).isOpen_range
          haveI : AlgebraicGeometry.IsIntegral c.chart.X.X.left := c.chart.X.integral
          have hdim1 : topologicalKrullDim (Set.range ⇑c.chart.eta) =
              topologicalKrullDim c.chart.X.X.left := by
            haveI : Nonempty (Set.range ⇑c.chart.eta) :=
              ⟨c.chart.eta.base ⟨p, c.chart.p_mem_V⟩, ⟨_, rfl⟩⟩
            exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
              c.chart.X.X.hom hopen.isOpenEmbedding_subtypeVal
          have hdim2 : topologicalKrullDim (Set.range ⇑c.chart.eta) =
              topologicalKrullDim c.chart.V.toScheme :=
            hrange_etale c.chart.eta (c.chart.V.ι ≫ W.hom)
              c.chart.X.X.hom c.chart.eta_over_base
          have hdim3 : topologicalKrullDim c.chart.V.toScheme =
              topologicalKrullDim W.left :=
            TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
              W.hom c.chart.V.ι.isOpenEmbedding
          exact hdim1.symm.trans (hdim2.trans hdim3)
        have hXp : topologicalKrullDim c_p.chart.X.toComplex.X.left = d := by
          have h2 : c_p.chart.X.toComplex.X = c_p.chart.X.X := rfl
          rw [h2, hchartdim U₁ p c_p]
          exact hd1
        have hXq : topologicalKrullDim c_q.chart.X.toComplex.X.left = d := by
          have h2 : c_q.chart.X.toComplex.X = c_q.chart.X.X := rfl
          rw [h2, hchartdim U₂ (f.left.base p) c_q]
          exact hd2
        rw [hXp, hXq]
      have hle_orbitτ : ∀ yC : CategoryTheory.MonoidalCategoryStruct.tensorUnit (Over (Spec (CommRingCat.of ℂ))) ⟶
            c_p.chart.X.toComplex.X,
          topologicalKrullDim
            (TauCeti.SchemeAction.orbit
              (TauCeti.SplitTorus.groupScheme ℂ (Fin c_q.chart.X.toComplex.rank)).X
              (yC ≫ τ)) ≤
          topologicalKrullDim
            (TauCeti.SchemeAction.orbit
              (TauCeti.SplitTorus.groupScheme ℂ (Fin c_p.chart.X.toComplex.rank)).X
              yC) := by
        intro yC
        -- Generic points lie in every nonempty open; open embeddings preserve them.
        have hgen_mem : ∀ {α : Type} [TopologicalSpace α] {x : α},
            IsGenericPoint x Set.univ → ∀ {U : Set α}, IsOpen U →
              U.Nonempty → x ∈ U := by
          intro α _ x hx U hUopen hUne
          by_contra hxU
          have hsub : closure ({x} : Set α) ⊆ Uᶜ :=
            closure_minimal (Set.singleton_subset_iff.mpr hxU)
              (isClosed_compl_iff.mpr hUopen)
          rw [hx.def] at hsub
          obtain ⟨y, hyU⟩ := hUne
          exact (hsub (Set.mem_univ y)) hyU
        have hdense_open : ∀ {α : Type} [TopologicalSpace α]
            [IrreducibleSpace α] {s : Set α}, IsOpen s → s.Nonempty →
            Dense s := by
          intro α _ _ s hsopen hsne y
          by_contra hy
          have hirr := IrreducibleSpace.isIrreducible_univ α
          obtain ⟨z, -, hzU, hzs⟩ := hirr.isPreirreducible
            (closure s)ᶜ s (isOpen_compl_iff.mpr isClosed_closure) hsopen
            ⟨y, Set.mem_univ y, hy⟩ ⟨hsne.some, Set.mem_univ _, hsne.some_mem⟩
          exact hzU (subset_closure hzs)
        have hgen_openEmb : ∀ {α β : Type} [TopologicalSpace α]
            [TopologicalSpace β] [IrreducibleSpace β] {i : α → β}
            (hi : Topology.IsOpenEmbedding i) {a : α},
            IsGenericPoint a Set.univ → IsGenericPoint (i a) Set.univ := by
          intro α β _ _ _ i hi a ha
          show closure ({i a} : Set β) = Set.univ
          apply Set.eq_univ_of_forall
          intro y
          by_contra hy
          have hdense : Dense (Set.range i) :=
            hdense_open (s := Set.range i) hi.isOpenMap.isOpen_range
              ⟨i a, a, rfl⟩
          obtain ⟨w, hwU, ⟨z, rfl⟩⟩ :=
            hdense.inter_open_nonempty _ (isOpen_compl_iff.mpr isClosed_closure)
              ⟨y, hy⟩
          have hmem : a ∈ i ⁻¹' (closure ({i a} : Set β))ᶜ :=
            hgen_mem (U := i ⁻¹' (closure ({i a} : Set β))ᶜ) ha
              (hi.continuous.isOpen_preimage _
                (isOpen_compl_iff.mpr isClosed_closure)) ⟨z, hwU⟩
          exact hmem (subset_closure (Set.mem_singleton (i a)))
        have hgen_openEmb_of : ∀ {α β : Type} [TopologicalSpace α]
            [TopologicalSpace β] {i : α → β} (hi : Topology.IsOpenEmbedding i)
            {a : α}, IsGenericPoint (i a) Set.univ →
            IsGenericPoint a Set.univ := by
          intro α β _ _ i hi a ha
          show closure ({a} : Set α) = Set.univ
          apply Set.eq_univ_of_forall
          intro y
          by_contra hy
          have hmem := hgen_mem (U := i '' (closure ({a} : Set α))ᶜ) ha
            (hi.isOpenMap _ (isOpen_compl_iff.mpr isClosed_closure))
            ⟨i y, ⟨y, hy, rfl⟩⟩
          obtain ⟨z, hzU, hzz⟩ := hmem
          have hza : z = a := hi.injective hzz
          rw [hza] at hzU
          exact hzU (subset_closure (Set.mem_singleton a))
        have hirr_open : ∀ {W : Over (Spec (CommRingCat.of ℂ))}
            [AlgebraicGeometry.IsIntegral W.left] (V : W.left.Opens) (p : W.left) (hp : p ∈ V),
            IrreducibleSpace V.toScheme := by
          intro W _ V p hp
          have hξV : genericPoint W.left ∈ V := by
            by_contra hnot
            have hsub : closure ({genericPoint W.left} : Set W.left) ⊆
                (V : Set W.left)ᶜ :=
              closure_minimal (Set.singleton_subset_iff.mpr hnot)
                (isClosed_compl_iff.mpr V.is_open')
            rw [genericPoint_closure] at hsub
            exact (hsub (Set.mem_univ _)) hp
          have hgen : IsGenericPoint
              (⟨genericPoint W.left, hξV⟩ : V.toScheme) Set.univ := by
            rw [isGenericPoint_iff_specializes]
            intro z
            exact iff_of_true
              (Topology.IsInducing.subtypeVal.specializes_iff.mp
                (genericPoint_specializes z.val)) (Set.mem_univ z)
          exact { toPreirreducibleSpace :=
                    ⟨hgen.isIrreducible.isPreirreducible⟩,
                  toNonempty := ⟨⟨p, hp⟩⟩ }
        -- The rational map of `f` is the given partial isomorphism.
        obtain ⟨i₁, hi₁over, hi₁rat, -⟩ := hf.2.2.2
        haveI : AlgebraicGeometry.IsReduced W₁.left := inferInstance
        haveI : IsSeparated W₂.hom := inferInstance
        haveI : i₁.toPartialMap.IsOver W₁.hom W₂.hom := ⟨by
          show (i₁.iso.hom ≫ i₁.target.ι) ≫ W₂.hom = i₁.source.ι ≫ W₁.hom
          exact (Category.assoc _ _ _).trans hi₁over⟩
        have hequiv : i₁.toPartialMap.equiv f.left.toPartialMap :=
          Scheme.PartialMap.equiv.symm (Quotient.eq.mp hi₁rat)
        have hfeq : i₁.iso.hom ≫ i₁.target.ι = i₁.source.ι ≫ f.left :=
          (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated
            W₁.hom W₂.hom (Over.w f)).mp hequiv
        haveI : IrreducibleSpace W₁.left := inferInstance
        haveI : IrreducibleSpace W₂.left := inferInstance
        haveI : IrreducibleSpace c_p.chart.V.toScheme :=
          hirr_open c_p.chart.V p c_p.chart.p_mem_V
        haveI : IrreducibleSpace c_q.chart.V.toScheme :=
          hirr_open c_q.chart.V (f.left.base p) c_q.chart.p_mem_V
        haveI : IrreducibleSpace c_p.chart.X.X.left := by
          haveI : AlgebraicGeometry.IsIntegral c_p.chart.X.X.left := c_p.chart.X.integral
          infer_instance
        haveI : IrreducibleSpace c_q.chart.X.X.left := by
          haveI : AlgebraicGeometry.IsIntegral c_q.chart.X.X.left := c_q.chart.X.integral
          infer_instance
        haveI : IsOpenImmersion i₁.target.ι := inferInstance
        haveI : IsOpenImmersion c_p.chart.V.ι := inferInstance
        haveI : IsOpenImmersion c_q.chart.V.ι := inferInstance
        haveI : IsOpenImmersion c_q.chart.X.toComplex.embedding.left :=
          c_q.chart.X.toComplex.embedding_isOpenImmersion
        -- `f` sends the generic point to the generic point.
        have hη1src : genericPoint W₁.left ∈ (i₁.source : Set W₁.left) := by
          by_contra hnot
          have hsub : closure ({genericPoint W₁.left} : Set W₁.left) ⊆
              (i₁.source : Set W₁.left)ᶜ :=
            closure_minimal (Set.singleton_subset_iff.mpr hnot)
              (isClosed_compl_iff.mpr i₁.source.is_open')
          rw [genericPoint_closure] at hsub
          obtain ⟨y, hy⟩ := i₁.dense_source.nonempty
          exact (hsub (Set.mem_univ y)) hy
        have hηsrc_gen : IsGenericPoint
            (⟨genericPoint W₁.left, hη1src⟩ : i₁.source.toScheme) Set.univ := by
          rw [isGenericPoint_iff_specializes]
          intro z
          exact iff_of_true
            (Topology.IsInducing.subtypeVal.specializes_iff.mp
              (genericPoint_specializes z.val)) (Set.mem_univ z)
        have hiso_gen : IsGenericPoint
            (i₁.iso.hom ⟨genericPoint W₁.left, hη1src⟩) Set.univ := by
          have h := hηsrc_gen.image i₁.iso.hom.continuous
          have hsurj : Function.Surjective ⇑i₁.iso.hom := by
            intro y
            refine ⟨i₁.iso.inv.base y, ?_⟩
            have hh := congrFun (congrArg (fun k => k.base)
              i₁.iso.inv_hom_id) y
            exact hh
          have h2 : closure (⇑i₁.iso.hom '' Set.univ) = Set.univ := by
            rw [Set.image_univ, hsurj.range_eq, closure_univ]
          exact h2 ▸ h
        have hfpt : f.left.base (genericPoint W₁.left) =
            i₁.target.ι.base
              (i₁.iso.hom.base ⟨genericPoint W₁.left, hη1src⟩) := by
          have h := congrFun (congrArg (fun k => k.base) hfeq)
            ⟨genericPoint W₁.left, hη1src⟩
          simp only [Scheme.Hom.comp_apply] at h
          exact h.symm
        have hfgen : IsGenericPoint (f.left.base (genericPoint W₁.left))
            Set.univ := by
          rw [hfpt]
          exact hgen_openEmb i₁.target.ι.isOpenEmbedding hiso_gen
        -- Hence `fr` and then `τ` send generic points to generic points.
        have hξpW : c_p.chart.V.ι.base (genericPoint c_p.chart.V.toScheme) =
            genericPoint W₁.left :=
          (hgen_openEmb c_p.chart.V.ι.isOpenEmbedding
            (genericPoint_spec c_p.chart.V.toScheme)).eq
            (genericPoint_spec W₁.left)
        have hfrgen : IsGenericPoint (fr.base (genericPoint c_p.chart.V.toScheme))
            Set.univ := by
          apply hgen_openEmb_of c_q.chart.V.ι.isOpenEmbedding
          have h := congrFun (congrArg (fun k => k.base) hιeq)
            (genericPoint c_p.chart.V.toScheme)
          simp only [Scheme.Hom.comp_apply] at h
          rw [← h, hξpW]
          exact hfgen
        have heta_p_gen : IsGenericPoint
            (c_p.chart.eta.base (genericPoint c_p.chart.V.toScheme)) Set.univ := by
          have h := (genericPoint_spec c_p.chart.V.toScheme).image
            c_p.chart.eta.continuous
          haveI : Etale c_p.chart.eta := c_p.chart.eta_etale
          haveI : UniversallyOpen c_p.chart.eta := inferInstance
          have hdense : Dense (Set.range ⇑c_p.chart.eta) :=
            hdense_open (Scheme.Hom.isOpenMap c_p.chart.eta).isOpen_range
              ⟨c_p.chart.eta.base xp, ⟨xp, rfl⟩⟩
          rwa [Set.image_univ, dense_iff_closure_eq.mp hdense] at h
        have heta_q_gen : IsGenericPoint
            (c_q.chart.eta.base (fr.base (genericPoint c_p.chart.V.toScheme)))
            Set.univ := by
          have h := hfrgen.image c_q.chart.eta.continuous
          haveI : Etale c_q.chart.eta := c_q.chart.eta_etale
          haveI : UniversallyOpen c_q.chart.eta := inferInstance
          have hdense : Dense (Set.range ⇑c_q.chart.eta) :=
            hdense_open (Scheme.Hom.isOpenMap c_q.chart.eta).isOpen_range
              ⟨c_q.chart.eta.base xq, ⟨xq, rfl⟩⟩
          rwa [Set.image_univ, dense_iff_closure_eq.mp hdense] at h
        have hτgen : IsGenericPoint
            (τ.left.base
              (c_p.chart.eta.base (genericPoint c_p.chart.V.toScheme)))
            Set.univ := by
          have h := congrFun (congrArg (fun k => k.base) hηeq)
            (genericPoint c_p.chart.V.toScheme)
          simp only [Scheme.Hom.comp_apply] at h
          rw [h]
          exact heta_q_gen
        have hτdense : Dense (Set.range ⇑τ.left) := by
          rw [dense_iff_closure_eq]
          apply Set.eq_univ_of_univ_subset
          rw [← hτgen.def]
          exact closure_minimal
            (Set.singleton_subset_iff.mpr (subset_closure ⟨_, rfl⟩))
            isClosed_closure
        -- Hence the torus homomorphism `g` has dense range.
        haveI : IrreducibleSpace
            (TauCeti.SplitTorus.groupScheme ℂ
              (Fin c_p.chart.X.toComplex.rank)).X.left := by
          rw [TauCeti.DiagonalizableGroup.groupScheme_X_left]
          infer_instance
        haveI : IrreducibleSpace
            (TauCeti.SplitTorus.groupScheme ℂ
              (Fin c_q.chart.X.toComplex.rank)).X.left := by
          rw [TauCeti.DiagonalizableGroup.groupScheme_X_left]
          infer_instance
        have hgmap_gen : IsGenericPoint
            (((CategoryTheory.Grp.forget
                (Over (Spec (CommRingCat.of ℂ)))).map g).left.base
              (genericPoint
                (TauCeti.SplitTorus.groupScheme ℂ
                  (Fin c_p.chart.X.toComplex.rank)).X.left)) Set.univ := by
          apply hgen_openEmb_of c_q.chart.X.toComplex.embedding.left.isOpenEmbedding
          have h := congrFun (congrArg (fun k => k.left.base) hg1)
            (genericPoint
              (TauCeti.SplitTorus.groupScheme ℂ
                (Fin c_p.chart.X.toComplex.rank)).X.left)
          have h' : ⇑τ.left
                (⇑c_p.chart.X.toComplex.embedding.left
                  (genericPoint
                    (TauCeti.SplitTorus.groupScheme ℂ
                      (Fin c_p.chart.X.toComplex.rank)).X.left)) =
              ⇑c_q.chart.X.toComplex.embedding.left
                (⇑((CategoryTheory.Grp.forget
                    (Over (Spec (CommRingCat.of ℂ)))).map g).left
                  (genericPoint
                    (TauCeti.SplitTorus.groupScheme ℂ
                      (Fin c_p.chart.X.toComplex.rank)).X.left)) := h
          rw [← h']
          have h2 := (genericPoint_spec _).image
            c_p.chart.X.toComplex.embedding.left.continuous
          rw [Set.image_univ,
            c_p.chart.X.toComplex.embedding_dense.closure_range] at h2
          have h3 := h2.image τ.left.continuous
          have h4 : closure (⇑τ.left '' Set.univ) = Set.univ := by
            rw [Set.image_univ, dense_iff_closure_eq.mp hτdense]
          exact h4 ▸ h3
        have hgdense : Dense (Set.range
            ⇑((CategoryTheory.Grp.forget
              (Over (Spec (CommRingCat.of ℂ)))).map g).left) := by
          rw [dense_iff_closure_eq]
          apply Set.eq_univ_of_univ_subset
          rw [← hgmap_gen.def]
          exact closure_minimal
            (Set.singleton_subset_iff.mpr (subset_closure ⟨_, rfl⟩))
            isClosed_closure
        -- Equivariance of `τ` for the orbit maps.
        have hident : TauCeti.orbitMap
              (TauCeti.SplitTorus.groupScheme ℂ
                (Fin c_p.chart.X.toComplex.rank)).X yC ≫ τ =
            (CategoryTheory.Grp.forget
              (Over (Spec (CommRingCat.of ℂ)))).map g ≫
              TauCeti.orbitMap
                (TauCeti.SplitTorus.groupScheme ℂ
                  (Fin c_q.chart.X.toComplex.rank)).X (yC ≫ τ) := by
          have key : ∀ {T : Over (Spec (CommRingCat.of ℂ))}
              (gT : T ⟶ (TauCeti.SplitTorus.groupScheme ℂ
                (Fin c_p.chart.X.toComplex.rank)).X),
              gT ≫ (TauCeti.orbitMap
                (TauCeti.SplitTorus.groupScheme ℂ
                  (Fin c_p.chart.X.toComplex.rank)).X yC ≫ τ) =
                gT ≫ ((CategoryTheory.Grp.forget
                  (Over (Spec (CommRingCat.of ℂ)))).map g ≫
                  TauCeti.orbitMap
                    (TauCeti.SplitTorus.groupScheme ℂ
                      (Fin c_q.chart.X.toComplex.rank)).X (yC ≫ τ)) := by
            intro T gT
            have hsmul : ∀ {T : Over (Spec (CommRingCat.of ℂ))}
                (gT : T ⟶ (TauCeti.SplitTorus.groupScheme ℂ
                  (Fin c_p.chart.X.toComplex.rank)).X)
                (x : T ⟶ c_p.chart.X.toComplex.X),
                (gT • x) ≫ τ =
                  ((gT ≫ (CategoryTheory.Grp.forget
                      (Over (Spec (CommRingCat.of ℂ)))).map g :
                      T ⟶ (TauCeti.SplitTorus.groupScheme ℂ
                        (Fin c_q.chart.X.toComplex.rank)).X) • (x ≫ τ)) := by
              intro T gT x
              rw [CategoryTheory.Hom.smul_def, CategoryTheory.Hom.smul_def]
              exact (Category.assoc (CartesianMonoidalCategory.lift gT x)
                  c_p.chart.X.toComplex.action.smul τ).trans
                ((congrArg (CartesianMonoidalCategory.lift gT x ≫ ·) hg2.symm).trans
                  ((Category.assoc _ _ _).symm.trans
                    (congrArg (· ≫ c_q.chart.X.toComplex.action.smul)
                      (CartesianMonoidalCategory.lift_map gT x
                        ((CategoryTheory.Grp.forget
                          (Over (Spec (CommRingCat.of ℂ)))).map g) τ))))
            calc gT ≫ (TauCeti.orbitMap
                  (TauCeti.SplitTorus.groupScheme ℂ
                    (Fin c_p.chart.X.toComplex.rank)).X yC ≫ τ)
                = (gT ≫ TauCeti.orbitMap
                    (TauCeti.SplitTorus.groupScheme ℂ
                      (Fin c_p.chart.X.toComplex.rank)).X yC) ≫ τ :=
                  (Category.assoc _ _ _).symm
              _ = (gT • (CategoryTheory.SemiCartesianMonoidalCategory.toUnit T ≫ yC)) ≫ τ :=
                  congrArg (· ≫ τ) (TauCeti.comp_orbitMap _ gT yC)
              _ = ((gT ≫ (CategoryTheory.Grp.forget
                    (Over (Spec (CommRingCat.of ℂ)))).map g :
                    T ⟶ (TauCeti.SplitTorus.groupScheme ℂ
                      (Fin c_q.chart.X.toComplex.rank)).X) •
                    (CategoryTheory.SemiCartesianMonoidalCategory.toUnit T ≫
                      (yC ≫ τ))) :=
                  hsmul gT _
              _ = (gT ≫ (CategoryTheory.Grp.forget
                    (Over (Spec (CommRingCat.of ℂ)))).map g) ≫
                    TauCeti.orbitMap
                      (TauCeti.SplitTorus.groupScheme ℂ
                        (Fin c_q.chart.X.toComplex.rank)).X (yC ≫ τ) :=
                  (TauCeti.comp_orbitMap _
                    (gT ≫ (CategoryTheory.Grp.forget
                      (Over (Spec (CommRingCat.of ℂ)))).map g :
                      T ⟶ (TauCeti.SplitTorus.groupScheme ℂ
                        (Fin c_q.chart.X.toComplex.rank)).X)
                    (yC ≫ τ)).symm
              _ = gT ≫ ((CategoryTheory.Grp.forget
                    (Over (Spec (CommRingCat.of ℂ)))).map g ≫
                    TauCeti.orbitMap
                      (TauCeti.SplitTorus.groupScheme ℂ
                        (Fin c_q.chart.X.toComplex.rank)).X (yC ≫ τ)) :=
                  Category.assoc _ _ _
          have h1 := key (𝟙 _)
          simp only [CategoryTheory.Category.id_comp] at h1
          exact h1
        have hpt : ⇑τ.left ∘
            ⇑(TauCeti.orbitMap
              (TauCeti.SplitTorus.groupScheme ℂ
                (Fin c_p.chart.X.toComplex.rank)).X yC).left =
            ⇑(TauCeti.orbitMap
              (TauCeti.SplitTorus.groupScheme ℂ
                (Fin c_q.chart.X.toComplex.rank)).X (yC ≫ τ)).left ∘
              ⇑((CategoryTheory.Grp.forget
                (Over (Spec (CommRingCat.of ℂ)))).map g).left := by
          funext x
          have hh := congrFun (congrArg (fun k => k.left.base) hident) x
          simp only [Over.comp_left, Scheme.Hom.comp_apply] at hh
          exact hh
        have heq : ⇑(TauCeti.orbitMap
              (TauCeti.SplitTorus.groupScheme ℂ
                (Fin c_q.chart.X.toComplex.rank)).X (yC ≫ τ)).left ''
              Set.range
                ⇑((CategoryTheory.Grp.forget
                  (Over (Spec (CommRingCat.of ℂ)))).map g).left =
            ⇑τ.left '' (TauCeti.SchemeAction.orbit
              (TauCeti.SplitTorus.groupScheme ℂ
                (Fin c_p.chart.X.toComplex.rank)).X yC : Set c_p.chart.X.toComplex.X.left) := by
          calc ⇑(TauCeti.orbitMap
                (TauCeti.SplitTorus.groupScheme ℂ
                  (Fin c_q.chart.X.toComplex.rank)).X (yC ≫ τ)).left ''
                Set.range
                  ⇑((CategoryTheory.Grp.forget
                    (Over (Spec (CommRingCat.of ℂ)))).map g).left
              = Set.range (⇑(TauCeti.orbitMap
                    (TauCeti.SplitTorus.groupScheme ℂ
                      (Fin c_q.chart.X.toComplex.rank)).X (yC ≫ τ)).left ∘
                  ⇑((CategoryTheory.Grp.forget
                    (Over (Spec (CommRingCat.of ℂ)))).map g).left) :=
                (Set.range_comp _ _).symm
            _ = Set.range (⇑τ.left ∘
                  ⇑(TauCeti.orbitMap
                    (TauCeti.SplitTorus.groupScheme ℂ
                      (Fin c_p.chart.X.toComplex.rank)).X yC).left) :=
                congrArg Set.range hpt.symm
            _ = ⇑τ.left '' (TauCeti.SchemeAction.orbit
                  (TauCeti.SplitTorus.groupScheme ℂ
                    (Fin c_p.chart.X.toComplex.rank)).X yC :
                    Set c_p.chart.X.toComplex.X.left) := by
                exact (Set.range_comp _ _).trans
                  (congrArg (⇑τ.left '' ·)
                    (TauCeti.SchemeAction.orbit_def _ yC).symm)
        have hcl : TauCeti.SchemeAction.orbit
              (TauCeti.SplitTorus.groupScheme ℂ
                (Fin c_q.chart.X.toComplex.rank)).X (yC ≫ τ) ⊆
            closure (⇑τ.left '' (TauCeti.SchemeAction.orbit
              (TauCeti.SplitTorus.groupScheme ℂ
                (Fin c_p.chart.X.toComplex.rank)).X yC : Set c_p.chart.X.toComplex.X.left)) := by
          calc TauCeti.SchemeAction.orbit
                (TauCeti.SplitTorus.groupScheme ℂ
                  (Fin c_q.chart.X.toComplex.rank)).X (yC ≫ τ)
              = ⇑(TauCeti.orbitMap
                  (TauCeti.SplitTorus.groupScheme ℂ
                    (Fin c_q.chart.X.toComplex.rank)).X (yC ≫ τ)).left ''
                  Set.univ := by
                rw [TauCeti.SchemeAction.orbit_def, Set.image_univ]
            _ ⊆ ⇑(TauCeti.orbitMap
                  (TauCeti.SplitTorus.groupScheme ℂ
                    (Fin c_q.chart.X.toComplex.rank)).X (yC ≫ τ)).left ''
                  closure (Set.range
                    ⇑((CategoryTheory.Grp.forget
                      (Over (Spec (CommRingCat.of ℂ)))).map g).left) :=
                Set.image_mono (by
                  exact dense_iff_closure_eq.mp hgdense ▸ Set.Subset.rfl)
            _ ⊆ closure (⇑(TauCeti.orbitMap
                  (TauCeti.SplitTorus.groupScheme ℂ
                    (Fin c_q.chart.X.toComplex.rank)).X (yC ≫ τ)).left ''
                  Set.range
                    ⇑((CategoryTheory.Grp.forget
                      (Over (Spec (CommRingCat.of ℂ)))).map g).left) :=
                image_closure_subset_closure_image
                  (TauCeti.orbitMap _ (yC ≫ τ)).left.continuous
            _ = closure (⇑τ.left '' (TauCeti.SchemeAction.orbit
                  (TauCeti.SplitTorus.groupScheme ℂ
                    (Fin c_p.chart.X.toComplex.rank)).X yC : Set c_p.chart.X.toComplex.X.left)) := by
                rw [heq]
        -- Dimension comparison.
        haveI : AlgebraicGeometry.IsNoetherian
            c_p.chart.X.toComplex.X.left :=
          { __ := LocallyOfFiniteType.isLocallyNoetherian
              c_p.chart.X.toComplex.X.hom }
        haveI : TopologicalSpace.NoetherianSpace
            c_p.chart.X.toComplex.X.left := inferInstance
        haveI : LocallyOfFiniteType
            (TauCeti.SplitTorus.groupScheme ℂ
              (Fin c_p.chart.X.toComplex.rank)).X.hom := inferInstance
        haveI : QuasiCompact
            (TauCeti.SplitTorus.groupScheme ℂ
              (Fin c_p.chart.X.toComplex.rank)).X.hom := inferInstance
        haveI : CompactSpace
            (TauCeti.SplitTorus.groupScheme ℂ
              (Fin c_p.chart.X.toComplex.rank)).X.left :=
          AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace
            (TauCeti.SplitTorus.groupScheme ℂ
              (Fin c_p.chart.X.toComplex.rank)).X.hom
        haveI : TopologicalSpace.NoetherianSpace c_p.chart.X.X.left :=
          inferInstanceAs (TopologicalSpace.NoetherianSpace
            c_p.chart.X.toComplex.X.left)
        calc topologicalKrullDim
              (TauCeti.SchemeAction.orbit
                (TauCeti.SplitTorus.groupScheme ℂ
                  (Fin c_q.chart.X.toComplex.rank)).X (yC ≫ τ))
            ≤ topologicalKrullDim (closure (⇑τ.left ''
                (TauCeti.SchemeAction.orbit
                  (TauCeti.SplitTorus.groupScheme ℂ
                    (Fin c_p.chart.X.toComplex.rank)).X yC :
                  Set c_p.chart.X.toComplex.X.left))) :=
              Stacks.topologicalKrullDim_le_of_subset hcl
          _ ≤ topologicalKrullDim (closure (⇑τ.left ''
                closure (TauCeti.SchemeAction.orbit
                  (TauCeti.SplitTorus.groupScheme ℂ
                    (Fin c_p.chart.X.toComplex.rank)).X yC))) :=
              Stacks.topologicalKrullDim_le_of_subset
                (closure_mono (Set.image_mono subset_closure))
          _ ≤ topologicalKrullDim (closure (TauCeti.SchemeAction.orbit
                (TauCeti.SplitTorus.groupScheme ℂ
                  (Fin c_p.chart.X.toComplex.rank)).X yC)) :=
              @Stacks.AlgebraicGeometry.topologicalKrullDim_closure_image_le ℂ _ _ _ τ.left
                c_p.chart.X.toComplex.X.hom
                c_q.chart.X.toComplex.X.hom
                c_p.chart.X.toComplex.locallyOfFiniteType
                c_q.chart.X.toComplex.locallyOfFiniteType
                (inferInstanceAs (TopologicalSpace.NoetherianSpace
                  c_p.chart.X.toComplex.X.left))
                (Over.w τ) _ isClosed_closure
          _ = topologicalKrullDim (TauCeti.SchemeAction.orbit
                (TauCeti.SplitTorus.groupScheme ℂ
                  (Fin c_p.chart.X.toComplex.rank)).X yC) := by
              apply TauCeti.AlgebraicGeometry.topologicalKrullDim_closure_of_isLocallyClosed
                c_p.chart.X.toComplex.X.hom
              rw [TauCeti.SchemeAction.orbit_def]
              exact TauCeti.SchemeAction.isLocallyClosed_range_orbitMap _ _
      have horbitτ_eq : ∀ yC : CategoryTheory.MonoidalCategoryStruct.tensorUnit (Over (Spec (CommRingCat.of ℂ))) ⟶
            c_p.chart.X.toComplex.X,
          (∀ a, (yC ≫ τ).left a =
            c_q.chart.eta.base xq) →
          TauCeti.SchemeAction.orbit
              (TauCeti.SplitTorus.groupScheme ℂ (Fin c_q.chart.X.toComplex.rank)).X
              (yC ≫ τ) =
            TauCeti.SchemeAction.orbit
              (TauCeti.SplitTorus.groupScheme ℂ (Fin c_q.chart.X.toComplex.rank)).X
              (1 ≫ c_q.chart.X.toComplex.embedding) := by
        intro yC hyCpt
        -- The chart point `xq` is closed in `Vq`.
        have hxqclosed : IsClosed ({xq} : Set c_q.chart.V.toScheme) := by
          have h2 : ({xq} : Set c_q.chart.V.toScheme) =
              Subtype.val ⁻¹' ({f.left.base p} : Set W₂.left) := by
            ext x
            constructor
            · intro hx
              rw [Set.mem_singleton_iff] at hx
              subst hx
              exact rfl
            · intro hx
              rw [Set.mem_singleton_iff]
              exact Subtype.ext hx
          rw [h2]
          exact hqclosed.preimage continuous_subtype_val
        haveI : AlgebraicGeometry.IsIntegral c_q.chart.X.toComplex.X.left :=
          c_q.chart.X.toComplex.integral
        haveI : LocallyOfFiniteType c_q.chart.X.toComplex.X.hom :=
          c_q.chart.X.toComplex.locallyOfFiniteType
        haveI : IsSeparated c_q.chart.X.toComplex.X.hom :=
          c_q.chart.X.toComplex.separated
        haveI : LocallyOfFiniteType (c_q.chart.V.ι ≫ W₂.hom) := inferInstance
        -- Residue-field algebra structures over `ℂ` at `xq` and at `z = eta_q xq`.
        letI : Algebra ℂ (c_q.chart.X.toComplex.X.left.residueField
            (c_q.chart.eta.base xq)) :=
          ((Scheme.ΓSpecIso (.of ℂ)).inv ≫
            c_q.chart.X.toComplex.X.hom.appTop ≫
            c_q.chart.X.toComplex.X.left.Γevaluation _).hom.toAlgebra
        letI : Algebra ℂ (c_q.chart.V.toScheme.residueField xq) :=
          ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (c_q.chart.V.ι ≫ W₂.hom).appTop ≫
            c_q.chart.V.toScheme.Γevaluation xq).hom.toAlgebra
        have hf_over : c_q.chart.eta ≫ c_q.chart.X.toComplex.X.hom =
            c_q.chart.V.ι ≫ W₂.hom := c_q.chart.eta_over_base
        have hcomm : ((Scheme.ΓSpecIso (.of ℂ)).inv ≫
              c_q.chart.X.toComplex.X.hom.appTop ≫
              c_q.chart.X.toComplex.X.left.Γevaluation
                (c_q.chart.eta.base xq)) ≫
              c_q.chart.eta.residueFieldMap xq =
            (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (c_q.chart.V.ι ≫ W₂.hom).appTop ≫
              c_q.chart.V.toScheme.Γevaluation xq := by
          have hnat := Scheme.Γevaluation_naturality c_q.chart.eta xq
          have hcomp : (c_q.chart.eta ≫ c_q.chart.X.toComplex.X.hom).appTop =
              c_q.chart.X.toComplex.X.hom.appTop ≫ c_q.chart.eta.appTop :=
            Scheme.Hom.comp_appTop _ _
          rw [hf_over] at hcomp
          calc ((Scheme.ΓSpecIso (.of ℂ)).inv ≫
                c_q.chart.X.toComplex.X.hom.appTop ≫
                c_q.chart.X.toComplex.X.left.Γevaluation
                  (c_q.chart.eta.base xq)) ≫
                c_q.chart.eta.residueFieldMap xq
              = (Scheme.ΓSpecIso (.of ℂ)).inv ≫
                  c_q.chart.X.toComplex.X.hom.appTop ≫
                  (c_q.chart.X.toComplex.X.left.Γevaluation
                    (c_q.chart.eta.base xq) ≫
                    c_q.chart.eta.residueFieldMap xq) := by
                aesop_cat
            _ = (Scheme.ΓSpecIso (.of ℂ)).inv ≫
                  c_q.chart.X.toComplex.X.hom.appTop ≫
                  (c_q.chart.eta.appTop ≫
                    c_q.chart.V.toScheme.Γevaluation xq) :=
                congrArg (fun k => (Scheme.ΓSpecIso (.of ℂ)).inv ≫
                  c_q.chart.X.toComplex.X.hom.appTop ≫ k) hnat
            _ = ((Scheme.ΓSpecIso (.of ℂ)).inv ≫
                  (c_q.chart.X.toComplex.X.hom.appTop ≫
                    c_q.chart.eta.appTop)) ≫
                  c_q.chart.V.toScheme.Γevaluation xq := by
                aesop_cat
            _ = (Scheme.ΓSpecIso (.of ℂ)).inv ≫
                  (c_q.chart.V.ι ≫ W₂.hom).appTop ≫
                  c_q.chart.V.toScheme.Γevaluation xq :=
                congrArg (fun k => ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ k) ≫
                  c_q.chart.V.toScheme.Γevaluation xq) hcomp.symm
        let φ : c_q.chart.X.toComplex.X.left.residueField
              (c_q.chart.eta.base xq) →ₐ[ℂ]
              c_q.chart.V.toScheme.residueField xq :=
          { (c_q.chart.eta.residueFieldMap xq).hom with
            commutes' := fun r => ConcreteCategory.congr_hom hcomm r }
        have hφinj : Function.Injective φ :=
          (c_q.chart.eta.residueFieldMap xq).hom.injective
        -- The algebra map `ℂ → κ(xq)` is surjective.
        have hsurj_xq : Function.Surjective
            (algebraMap ℂ (c_q.chart.V.toScheme.residueField xq)) := by
          let hiso := residueFieldIsoBase (c_q.chart.V.ι ≫ W₂.hom) xq hxqclosed
          have hmap : (Scheme.ΓSpecIso (.of ℂ)).inv ≫
                (c_q.chart.V.ι ≫ W₂.hom).appTop ≫
                c_q.chart.V.toScheme.Γevaluation xq = hiso.inv := by
            have h1 := Stacks.AlgebraicGeometry.fromSpecResidueField_comp xq (c_q.chart.V.ι ≫ W₂.hom)
            have h2 := SpecMap_residueFieldIsoBase_inv
              (c_q.chart.V.ι ≫ W₂.hom) xq hxqclosed
            exact Spec.map_injective (h1.symm.trans h2.symm)
          intro w
          refine ⟨hiso.hom.hom w, ?_⟩
          have hcongr := ConcreteCategory.congr_hom hmap (hiso.hom.hom w)
          have hinv : hiso.inv.hom (hiso.hom.hom w) = w :=
            ConcreteCategory.congr_hom (Iso.hom_inv_id hiso) w
          exact hcongr.trans hinv
        -- Hence the algebra map `ℂ → κ(z)` is surjective.
        letI : Algebra ℂ (c_q.chart.X.X.left.residueField
            (c_q.chart.eta.base xq)) :=
          ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ c_q.chart.X.X.hom.appTop ≫
            c_q.chart.X.X.left.Γevaluation _).hom.toAlgebra
        have hsurj_z : Function.Surjective (algebraMap ℂ
            (c_q.chart.X.X.left.residueField
              (c_q.chart.eta.base xq))) := by
          intro w
          obtain ⟨c, hc⟩ := hsurj_xq (φ w)
          refine ⟨c, hφinj ?_⟩
          show φ (algebraMap ℂ
            (c_q.chart.X.toComplex.X.left.residueField
              (c_q.chart.eta.base xq)) c) = φ w
          rw [φ.commutes]
          exact hc
        -- The section of `Xq` at `z` exhibits `z` as a closed point.
        haveI : Nontrivial (c_q.chart.X.X.left.residueField
            (c_q.chart.eta.base xq)) := inferInstance
        have hbi : Function.Bijective (algebraMap ℂ
            (c_q.chart.X.X.left.residueField
              (c_q.chart.eta.base xq))) :=
          ⟨(algebraMap ℂ _).injective, hsurj_z⟩
        let e : ℂ ≃+* c_q.chart.X.X.left.residueField
            (c_q.chart.eta.base xq) :=
          RingEquiv.ofBijective _ hbi
        let σ : Spec (.of ℂ) ⟶ c_q.chart.X.X.left :=
          Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
            c_q.chart.X.X.left.fromSpecResidueField _
        have hσcomp : σ ≫ c_q.chart.X.X.hom = 𝟙 _ := by
          have hΓz : (Scheme.ΓSpecIso (.of ℂ)).inv ≫
                c_q.chart.X.X.hom.appTop ≫
                c_q.chart.X.X.left.Γevaluation
                  (c_q.chart.eta.base xq) =
              CommRingCat.ofHom e.toRingHom := by
            apply CommRingCat.hom_ext
            ext c
            rfl
          calc σ ≫ c_q.chart.X.X.hom
              = Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
                  (c_q.chart.X.X.left.fromSpecResidueField
                    (c_q.chart.eta.base xq) ≫
                    c_q.chart.X.X.hom) :=
                Category.assoc _ _ _
            _ = Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
                  Spec.map (CommRingCat.ofHom e.toRingHom) :=
                congrArg _ (by rw [Stacks.AlgebraicGeometry.fromSpecResidueField_comp, hΓz])
            _ = 𝟙 _ := by
                rw [← Spec.map_comp]
                have hcomp : CommRingCat.ofHom e.toRingHom ≫
                    CommRingCat.ofHom e.symm.toRingHom = 𝟙 _ := by
                  ext c
                  simp
                rw [hcomp, Spec.map_id]
        haveI : IsClosedImmersion σ :=
          isClosedImmersion_of_comp_eq_id _ σ hσcomp
        have hzσ : σ (IsLocalRing.closedPoint ℂ) = c_q.chart.eta.base xq := by
          change c_q.chart.X.X.left.fromSpecResidueField
              (c_q.chart.eta.base xq)
              ((Spec.map (CommRingCat.ofHom e.symm.toRingHom))
                (IsLocalRing.closedPoint ℂ)) = _
          exact Scheme.fromSpecResidueField_apply _ _
        haveI : Subsingleton (Spec (.of ℂ)) :=
          PrimeSpectrum.subsingleton_iff_isField_of_isReduced.2
            ⟨⟨0, 1, zero_ne_one⟩, mul_comm,
              fun {a} ha => ⟨a⁻¹, mul_inv_cancel₀ ha⟩⟩
        have hzclosed : IsClosed ({c_q.chart.eta.base xq} :
            Set c_q.chart.X.X.left) := by
          have hrange : Set.range σ = {c_q.chart.eta.base xq} := by
            ext y
            constructor
            · rintro ⟨a, rfl⟩
              have ha : a = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
              subst ha
              exact Set.mem_singleton_iff.mpr hzσ
            · intro hy
              exact ⟨IsLocalRing.closedPoint ℂ, by
                rw [hzσ, Set.mem_singleton_iff.mp hy]⟩
          rw [← hrange]
          have hcl := (IsClosedImmersion.isClosedEmbedding σ).isClosedMap _
            isClosed_univ
          rwa [Set.image_univ] at hcl
        have hzclosed2 : IsClosed ({c_q.chart.eta.base xq} :
            Set c_q.chart.X.toComplex.X.left) := hzclosed
        -- Pick `t` in the torus over `z`; it is closed, hence rational.
        have htmem : c_q.chart.eta.base xq ∈
            Set.range c_q.chart.X.toComplex.embedding.left := by
          have h2 := (c_q.torus_preimage xq).1 hq
          rwa [hrange_gen c_q.chart.X] at h2
        obtain ⟨t, ht⟩ := htmem
        haveI : IsOpenImmersion c_q.chart.X.toComplex.embedding.left :=
          c_q.chart.X.toComplex.embedding_isOpenImmersion
        have htclosed : IsClosed ({t} : Set
            (TauCeti.SplitTorus.groupScheme ℂ
              (Fin c_q.chart.X.toComplex.rank)).X.left) := by
          have hinj : Function.Injective
              c_q.chart.X.toComplex.embedding.left :=
            c_q.chart.X.toComplex.embedding.left.isOpenEmbedding.injective
          have hpre : c_q.chart.X.toComplex.embedding.left ⁻¹'
                {c_q.chart.eta.base xq} = {t} := by
            ext y
            simp only [Set.mem_preimage, Set.mem_singleton_iff]
            rw [← ht]
            exact Set.mem_singleton_iff.trans hinj.eq_iff
          rw [← hpre]
          exact hzclosed2.preimage
            c_q.chart.X.toComplex.embedding.left.continuous
        let tsec : CategoryTheory.MonoidalCategoryStruct.tensorUnit
              (Over (Spec (CommRingCat.of ℂ))) ⟶
              (TauCeti.SplitTorus.groupScheme ℂ
                (Fin c_q.chart.X.toComplex.rank)).X :=
          Over.homMk (pointOfClosedPoint
            (TauCeti.SplitTorus.groupScheme ℂ
              (Fin c_q.chart.X.toComplex.rank)).X.hom t htclosed)
            (pointOfClosedPoint_comp _ _ _)
        -- The section `yC ≫ τ` equals the translate of `1 ≫ emb` by `tsec`.
        have hleft : (yC ≫ τ).left =
            (tsec • (1 ≫ c_q.chart.X.toComplex.embedding)).left := by
          apply ext_of_apply_closedPoint_eq c_q.chart.X.toComplex.X.hom
          · exact Over.w _
          · exact Over.w _
          · have hcomp := TauCeti.SchemeAction.left_comp_orbitMap_left
              (TauCeti.SplitTorus.groupScheme ℂ
                (Fin c_q.chart.X.toComplex.rank)).X
              (1 ≫ c_q.chart.X.toComplex.embedding) tsec
            have happ := congrFun (congrArg (fun k => k.base) hcomp)
              (IsLocalRing.closedPoint ℂ)
            simp only [Scheme.Hom.comp_apply] at happ
            have hemb := congrFun (congrArg (fun k => k.left.base)
              (horbitEmb c_q.chart.X.toComplex))
              (tsec.left.base (IsLocalRing.closedPoint ℂ))
            have htsec : tsec.left.base (IsLocalRing.closedPoint ℂ) = t :=
              pointOfClosedPoint_apply _ _ _ _
            exact (hyCpt _).trans (ht.symm.trans
              ((congrArg c_q.chart.X.toComplex.embedding.left.base htsec).symm.trans
                (hemb.symm.trans happ)))
        have hseq : yC ≫ τ =
            tsec • (1 ≫ c_q.chart.X.toComplex.embedding) := by
          ext
          exact hleft
        rw [hseq]
        exact TauCeti.SchemeAction.orbit_smul _ tsec _
      obtain ⟨yC, hyC⟩ := hyC_exists
      have hypt_notin : c_p.chart.eta.base xp ∉
          TauCeti.SchemeAction.orbit
            (TauCeti.SplitTorus.groupScheme ℂ (Fin c_p.chart.X.toComplex.rank)).X
            (1 ≫ c_p.chart.X.toComplex.embedding) := by
        rw [TauCeti.SchemeAction.orbit_def]
        intro hmem
        obtain ⟨t, ht⟩ := hmem
        apply hpnot
        have ht2 : c_p.chart.X.toComplex.embedding.left.base t =
            c_p.chart.eta.base xp := by
          have h := congrFun (congrArg (fun k => k.left.base)
            (horbitEmb c_p.chart.X.toComplex)) t
          have ht' : (TauCeti.orbitMap
              (TauCeti.SplitTorus.groupScheme ℂ (Fin c_p.chart.X.toComplex.rank)).X
              (1 ≫ c_p.chart.X.toComplex.embedding)).left.base t =
              c_p.chart.eta.base xp := ht
          exact h.symm.trans ht'
        have h1 : c_p.chart.eta.base xp ∈
            Set.range c_p.chart.X.toComplex.embedding.left.base := ⟨t, ht2⟩
        rw [← hrange_gen c_p.chart.X] at h1
        exact (c_p.torus_preimage xp).2 h1
      have hlt : topologicalKrullDim
            (TauCeti.SchemeAction.orbit
              (TauCeti.SplitTorus.groupScheme ℂ (Fin c_p.chart.X.toComplex.rank)).X
              yC) <
          topologicalKrullDim
            (TauCeti.SchemeAction.orbit
              (TauCeti.SplitTorus.groupScheme ℂ (Fin c_p.chart.X.toComplex.rank)).X
              (1 ≫ c_p.chart.X.toComplex.embedding)) := by
        apply TauCeti.SchemeAction.topologicalKrullDim_orbit_lt_of_mem_orbitBoundary
          (G := (TauCeti.SplitTorus.groupScheme ℂ
            (Fin c_p.chart.X.toComplex.rank)).X) (a := IsLocalRing.closedPoint ℂ)
        have hyCa := hyC (IsLocalRing.closedPoint ℂ)
        rw [TauCeti.SchemeAction.mem_orbitBoundary, hyCa]
        refine ⟨?_, hypt_notin⟩
        have horbit : TauCeti.SchemeAction.orbit
              (TauCeti.SplitTorus.groupScheme ℂ (Fin c_p.chart.X.toComplex.rank)).X
              (1 ≫ c_p.chart.X.toComplex.embedding) =
            Set.range c_p.chart.X.toComplex.embedding.left := by
          rw [TauCeti.SchemeAction.orbit_def]
          exact congrArg (fun k => Set.range k.left) (horbitEmb c_p.chart.X.toComplex)
        rw [TauCeti.SchemeAction.orbitClosure_def, horbit]
        have hdense : DenseRange c_p.chart.X.toComplex.embedding.left :=
          c_p.chart.X.toComplex.embedding_dense
        rw [hdense.closure_range]
        exact Set.mem_univ _
      have hτy : ∀ a, (yC ≫ τ).left a = c_q.chart.eta.base xq := by
        intro a
        have h1 : (yC ≫ τ).left a = τ.left.base (yC.left a) := rfl
        rw [h1, hyC, hη]
      have heqτ := horbitτ_eq yC hτy
      have hle := hle_orbitτ yC
      rw [heqτ] at hle
      have hchain : topologicalKrullDim
            (TauCeti.SchemeAction.orbit
              (TauCeti.SplitTorus.groupScheme ℂ (Fin c_q.chart.X.toComplex.rank)).X
              (1 ≫ c_q.chart.X.toComplex.embedding)) <
          topologicalKrullDim
            (TauCeti.SchemeAction.orbit
              (TauCeti.SplitTorus.groupScheme ℂ (Fin c_q.chart.X.toComplex.rank)).X
              (1 ≫ c_q.chart.X.toComplex.embedding)) := by
        calc topologicalKrullDim
              (TauCeti.SchemeAction.orbit
                (TauCeti.SplitTorus.groupScheme ℂ (Fin c_q.chart.X.toComplex.rank)).X
                (1 ≫ c_q.chart.X.toComplex.embedding))
            ≤ topologicalKrullDim
              (TauCeti.SchemeAction.orbit
                (TauCeti.SplitTorus.groupScheme ℂ (Fin c_p.chart.X.toComplex.rank)).X
                yC) := hle
          _ < topologicalKrullDim
              (TauCeti.SchemeAction.orbit
                (TauCeti.SplitTorus.groupScheme ℂ (Fin c_p.chart.X.toComplex.rank)).X
                (1 ≫ c_p.chart.X.toComplex.embedding)) := hlt
          _ = topologicalKrullDim
              (TauCeti.SplitTorus.groupScheme ℂ
                (Fin c_p.chart.X.toComplex.rank)).X.left :=
              hdim_orbitEmb c_p.chart.X.toComplex
          _ = topologicalKrullDim c_p.chart.X.toComplex.X.left :=
              (hdimX_eq c_p.chart.X.toComplex).symm
          _ = topologicalKrullDim c_q.chart.X.toComplex.X.left := hdimXp_eq_Xq
          _ = topologicalKrullDim
              (TauCeti.SplitTorus.groupScheme ℂ
                (Fin c_q.chart.X.toComplex.rank)).X.left :=
              hdimX_eq c_q.chart.X.toComplex
          _ = topologicalKrullDim
              (TauCeti.SchemeAction.orbit
                (TauCeti.SplitTorus.groupScheme ℂ (Fin c_q.chart.X.toComplex.rank)).X
                (1 ≫ c_q.chart.X.toComplex.embedding)) :=
              (hdim_orbitEmb c_q.chart.X.toComplex).symm
      exact (lt_irrefl _) hchain
  ext p
  constructor
  · intro hp
    obtain ⟨r, ⟨hrclosure, hrU⟩, hrclosed⟩ := nonempty_inter_closedPoints
      (Z := closure {p} ∩ (U₁ : Set W₁.left))
      ⟨p, subset_closure rfl, hp⟩
      (isClosed_closure.isLocallyClosed.inter U₁.isOpen.isLocallyClosed)
    have hspec : p ⤳ r := specializes_iff_mem_closure.2 hrclosure
    have hspecf : f.left.base p ⤳ f.left.base r := hspec.map f.left.continuous
    exact hspecf.mem_open U₂.isOpen ((hclosed r hrclosed).1 hrU)
  · intro hp
    obtain ⟨r, ⟨hrclosure, hrpre⟩, hrclosed⟩ := nonempty_inter_closedPoints
      (Z := closure {p} ∩ ((f.left ⁻¹ᵁ U₂ : W₁.left.Opens) : Set W₁.left))
      ⟨p, subset_closure rfl, hp⟩
      (isClosed_closure.isLocallyClosed.inter (f.left ⁻¹ᵁ U₂).isOpen.isLocallyClosed)
    have hrU : r ∈ U₁ := (hclosed r hrclosed).2 hrpre
    exact (specializes_iff_mem_closure.2 hrclosure).mem_open U₁.isOpen hrU

end HodgeAtoms
