module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.points_conservative.relativeCechTotalSite_chartNeighborhoodFunctor
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.AlgebraicGeometry.Sites.Etale
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.precoverage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Étale neighborhoods over an étale chart map refine the total-site covers over that chart. -/
@[blueprint "relativeCechTotalSite_chartNeighborhoodFunctor_isCocontinuous"]
theorem relativeCechTotalSite_chartNeighborhoodFunctor_isCocontinuous
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) (n : SemiSimplexCategoryᵒᵖ)
    (T : Scheme.{u}) (φ : AlgSpace.ofScheme.obj T ⟶ D.obj n)
    (hφ : IsEtaleSpaceHom φ) :
    (relativeCechTotalSite_chartNeighborhoodFunctor D n T φ hφ).IsCocontinuous
      (AlgebraicGeometry.Scheme.smallEtaleTopology T)
      (SimplicialSpaceEtaleSite.topology D) := by
  classical
  set F := relativeCechTotalSite_chartNeighborhoodFunctor D n T φ hφ with hFdef
  constructor
  intro U S hS
  -- The key step: induct on the generating derivation of the total-site covering sieve.
  have key : ∀ (X : SimplicialSpaceEtaleSite D) (S : Sieve X),
      Precoverage.Saturate (SimplicialSpaceEtaleSite.precoverage D) X S →
      ∀ (U : T.Etale) (f₀ : F.obj U ⟶ X),
        (S.pullback f₀).functorPullback F ∈
          AlgebraicGeometry.Scheme.smallEtaleTopology T U := by
    intro X S hS
    induction hS with
    | of X R₀ hR₀ =>
      intro U f₀
      rw [SimplicialSpaceEtaleSite.precoverage_mem_iff] at hR₀
      obtain ⟨hZero, hsurj⟩ := hR₀
      have hR₀iso : ∀ ⦃W : SimplicialSpaceEtaleSite D⦄ (f : W ⟶ X), R₀ f →
          IsIso f.hom.right ∧ IsEtaleSpaceHom (SimplicialSpaceEtaleSite.source.map f) := hZero
      have hStable : MorphismProperty.IsStableUnderComposition @Etale :=
        ⟨fun {X Y Z} f g hf hg => @AlgebraicGeometry.Etale.etale_comp X Y f Z g hf hg⟩
      have hbase : (Sieve.functorPullback F ((Sieve.generate R₀).pullback f₀)) ∈
          AlgebraicGeometry.Scheme.smallEtaleTopology T U := by
        change (Sieve.functorPullback F ((Sieve.generate R₀).pullback f₀)) ∈
          T.smallGrothendieckTopology (P := @Etale) U
        rw [@Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology
          @Etale @Etale T hStable inferInstance inferInstance inferInstance inferInstance le_rfl]
        refine (@Scheme.mem_toGrothendieck_smallPretopology
          @Etale @Etale T hStable inferInstance inferInstance inferInstance inferInstance U _).mpr ?_
        intro x
        let T' : Scheme.{u} := U.left
        set Sx : Scheme.{u} := Spec (T'.residueField x) with hSxdef
        let fx : Sx ⟶ T' := T'.fromSpecResidueField x
        set AB : AlgSpace.{u} := SimplicialSpaceEtaleSite.source.obj X with hABdef
        -- The section of `AB` over `T'` classified by `f₀`.
        let ℓ : AlgSpace.ofScheme.obj T' ⟶ AB := SimplicialSpaceEtaleSite.source.map f₀
        -- Transport: pick a covering arrow whose fibre hits the point `x`.
        set a : AB.obj.obj (op Sx) := ℓ.hom.app (op Sx) fx with hadef
        let c0 : FieldPoint AB.obj :=
          ⟨Sx, IsSpecOfField.ofSpec (T'.residueField x) (Field.toIsField _), a⟩
        obtain ⟨W, g', hg', y, hy⟩ := hsurj (Points.mk c0)
        obtain ⟨b, rfl⟩ := Points.exists_rep y
        obtain ⟨hg'iso, hg'etale⟩ := hR₀iso g' hg'
        -- Transport both points to one common spectrum of a field.
        have fieldPoints : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
          intro S hS
          obtain ⟨K, hK, ⟨e⟩⟩ := hS
          let _ := hK.toField
          let e : S ≅ Spec (CommRingCat.of K) := e
          refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
          rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
            Subsingleton.elim (e.hom a) (e.hom b)]
        have commonExtension : ∀ (a b : FieldPoint AB.obj),
            (Points.mk a : Points AB.obj) = Points.mk b →
            ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (j₁ : L ⟶ a.S) (j₂ : L ⟶ b.S),
              AB.obj.map j₁.op a.x = AB.obj.map j₂.op b.x := by
          intro a b h
          have he := Points.eqvGen_of_mk_eq h
          clear h
          induction he with
          | rel a b h => exact h
          | refl a => exact ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, rfl⟩
          | symm a b _ ih =>
            obtain ⟨L, hL, j₁, j₂, hj⟩ := ih
            exact ⟨L, hL, j₂, j₁, hj.symm⟩
          | trans a b c _ _ ih₁ ih₂ =>
            obtain ⟨L, hL, j₁, j₂, hj⟩ := ih₁
            obtain ⟨M, hM, k₁, k₂, hk⟩ := ih₂
            obtain ⟨xL⟩ := (fieldPoints hL).2
            obtain ⟨xM⟩ := (fieldPoints hM).2
            obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback
              (f := j₂) (g := k₁) xL xM ((fieldPoints b.isSpecOfField).1.elim _ _)
            let P : Scheme.{u} := Limits.pullback j₂ k₁
            let pr₁ : P ⟶ L := Limits.pullback.fst j₂ k₁
            let pr₂ : P ⟶ M := Limits.pullback.snd j₂ k₁
            have hpr : pr₁ ≫ j₂ = pr₂ ≫ k₁ := Limits.pullback.condition
            let n : Spec (P.residueField z) ⟶ P := P.fromSpecResidueField z
            refine ⟨Spec (P.residueField z), ⟨P.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              n ≫ pr₁ ≫ j₁, n ≫ pr₂ ≫ k₂, ?_⟩
            calc AB.obj.map (n ≫ pr₁ ≫ j₁).op a.x
                = AB.obj.map (n ≫ pr₁).op (AB.obj.map j₁.op a.x) := by
                  simp only [op_comp, Functor.map_comp, types_comp_apply]
              _ = AB.obj.map (n ≫ pr₁).op (AB.obj.map j₂.op b.x) := congrArg _ hj
              _ = AB.obj.map (n ≫ pr₁ ≫ j₂).op b.x := by
                  simp only [op_comp, Functor.map_comp, types_comp_apply]
              _ = AB.obj.map (n ≫ pr₂ ≫ k₁).op b.x := by rw [hpr]
              _ = AB.obj.map (n ≫ pr₂).op (AB.obj.map k₁.op b.x) := by
                  simp only [op_comp, Functor.map_comp, types_comp_apply]
              _ = AB.obj.map (n ≫ pr₂).op (AB.obj.map k₂.op c.x) := congrArg _ hk
              _ = AB.obj.map (n ≫ pr₂ ≫ k₂).op c.x := by
                  simp only [op_comp, Functor.map_comp, types_comp_apply]
        let AW : AlgSpace.{u} := SimplicialSpaceEtaleSite.source.obj W
        let gℓ : AW ⟶ AB := SimplicialSpaceEtaleSite.source.map g'
        let a₁ : FieldPoint AB.obj := ⟨b.S, b.isSpecOfField, gℓ.hom.app (op b.S) b.x⟩
        obtain ⟨L, hL, j₁, j₂, hj⟩ := commonExtension a₁ c0
          (by simpa only [Points.map_mk] using hy)
        change L ⟶ b.S at j₁
        change L ⟶ Sx at j₂
        let qL : AW.obj.obj (op L) := AW.obj.map j₁.op b.x
        let fL : L ⟶ T' := j₂ ≫ fx
        have hEq : gℓ.hom.app (op L) qL = ℓ.hom.app (op L) fL := by
          calc gℓ.hom.app (op L) qL
              = AB.obj.map j₁.op (gℓ.hom.app (op b.S) b.x) :=
                gℓ.hom.naturality_apply j₁.op b.x
            _ = AB.obj.map j₂.op a := hj
            _ = ℓ.hom.app (op L) fL := by
                have hnat := ℓ.hom.naturality_apply j₂.op fx
                have hfeq : (AlgSpace.ofScheme.obj T').obj.map j₂.op fx = fL := rfl
                rw [hfeq] at hnat
                rw [hadef]
                exact hnat.symm
        -- Representability of `gℓ` along the section classified by `ℓ`.
        set w' : AB.obj.obj (op T') := ℓ.hom.app (op T') (𝟙 T') with hw'def
        have hEq2 : (yonedaEquiv.symm w').app (op L) fL = ℓ.hom.app (op L) fL := by
          have h := ℓ.hom.naturality_apply fL.op (𝟙 T')
          rw [show (AlgSpace.ofScheme.obj T').obj.map fL.op (𝟙 T') = fL from rfl,
            ← hw'def] at h
          exact h.symm
        let tT : (schemeStack T').toSchPseudofunctor.StrongTrans
            (ofAlgSpace AB).toSchPseudofunctor :=
          HodgeAtoms.Stack.ofPresheafHom (yonedaEquiv.symm w')
        obtain ⟨R, hR⟩ := ((isEtaleSpaceHom_iff _).1 hg'etale).2.2 T' tT
        obtain ⟨π, hp⟩ := hR
        let p : π.U ⟶ T' := yoneda.preimage (π.a ≫ R.toBase)
        have hp' : Etale p := hp
        let s : R.space.obj (op π.U) := π.a.app (op π.U) (𝟙 π.U)
        let obj := (R.equiv (op π.U)).obj
          (show ULift.{u + 1} (Discrete (R.space.obj (op π.U))) from ⟨⟨s⟩⟩)
        have hsnd : pt (yoneda.obj T') obj.snd = p := by
          have h1 : R.toBase.app (op π.U) s = pt (yoneda.obj T') obj.snd := rfl
          have h2 : (π.a ≫ R.toBase).app (op π.U) (𝟙 π.U) = p := by
            have hmp : yoneda.map p = π.a ≫ R.toBase := yoneda.map_preimage _
            rw [← hmp]
            exact Category.id_comp p
          exact h1.symm.trans h2
        have hkey : gℓ.hom.app (op π.U) (pt AW.obj obj.fst) = AB.obj.map p.op w' := by
          have h := hom_eq AB.obj obj.iso.hom
          have h2 : pt AB.obj ((tT.app ⟨op π.U⟩).toFunctor.obj obj.snd)
              = AB.obj.map p.op w' := by
            have e1 : pt AB.obj ((tT.app ⟨op π.U⟩).toFunctor.obj obj.snd)
                = (yonedaEquiv.symm w').app (op π.U) (pt (yoneda.obj T') obj.snd) := rfl
            calc pt AB.obj ((tT.app ⟨op π.U⟩).toFunctor.obj obj.snd)
                = (yonedaEquiv.symm w').app (op π.U) (pt (yoneda.obj T') obj.snd) := e1
              _ = (yonedaEquiv.symm w').app (op π.U) p := by rw [hsnd]
              _ = AB.obj.map p.op w' := rfl
          exact h.trans h2
        -- Transport the comparison into `R.space` along the equivalence at `op L`.
        haveI := R.isEquivalence (op L)
        let c : Limits.CategoricalPullback
            ((HodgeAtoms.Stack.ofPresheafHom gℓ.hom).app ⟨op L⟩).toFunctor
            ((tT.app ⟨op L⟩).toFunctor) :=
          { fst := ⟨⟨qL⟩⟩
            snd := ⟨⟨fL⟩⟩
            iso := eqToIso (by
              change (ULift.up (Discrete.mk (gℓ.hom.app (op L) qL))) =
                ULift.up (Discrete.mk ((yonedaEquiv.symm w').app (op L) fL))
              rw [hEq, hEq2]) }
        let r₀ := (R.equiv (op L)).objPreimage c
        let e : (R.equiv (op L)).obj r₀ ≅ c := (R.equiv (op L)).objObjPreimageIso c
        let rL : R.space.obj (op L) := pt R.space r₀
        have hrL : R.toBase.app (op L) rL = fL := by
          have h1 : R.toBase.app (op L) rL =
              pt (yoneda.obj T') (((R.equiv (op L)).obj r₀).snd) := by
            change R.toBase.app (op L) (pt R.space r₀) = _
            generalize r₀ = r
            rcases r with ⟨⟨r⟩⟩
            rfl
          have h2 : pt (yoneda.obj T') (((R.equiv (op L)).obj r₀).snd) = fL :=
            hom_eq (yoneda.obj T') e.hom.snd
          exact h1.trans h2
        let rLHom : yoneda.obj L ⟶ R.space := yonedaEquiv.symm rL
        have hrLHom : rLHom ≫ R.toBase = yoneda.map fL := by
          apply yonedaEquiv.injective
          dsimp only [rLHom]
          rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
          exact hrL
        let rep := π.isEtaleAtlas.relativelyRepresentable
        have hsurjSnd : Surjective (rep.snd rLHom) := π.isEtaleAtlas.surjective_snd rLHom
        obtain ⟨l⟩ := (fieldPoints hL).2
        obtain ⟨z, hz⟩ := hsurjSnd.surj l
        -- The étale neighbourhood of `U` at `x`.
        have hpU : Etale (p ≫ U.hom) :=
          AlgebraicGeometry.Etale.etale_comp p U.hom
        let Y : T.Etale := AlgebraicGeometry.Scheme.Etale.mk (p ≫ U.hom)
        let f : Y ⟶ U := MorphismProperty.Over.homMk p rfl
        let y : Y.left := rep.fst' rLHom z
        have hyx : f.left y = x := by
          have hsq : rep.fst' rLHom ≫ p = rep.snd rLHom ≫ fL := by
            apply yoneda.map_injective
            calc yoneda.map (rep.fst' rLHom ≫ p)
                = yoneda.map (rep.fst' rLHom) ≫ yoneda.map p := Functor.map_comp _ _ _
              _ = yoneda.map (rep.fst' rLHom) ≫ (π.a ≫ R.toBase) :=
                  congrArg (yoneda.map (rep.fst' rLHom) ≫ ·) (yoneda.map_preimage _)
              _ = (yoneda.map (rep.fst' rLHom) ≫ π.a) ≫ R.toBase := by
                  rw [Category.assoc]
              _ = (yoneda.map (rep.snd rLHom) ≫ rLHom) ≫ R.toBase := by
                  rw [rep.map_fst' rLHom, rep.w rLHom]
              _ = yoneda.map (rep.snd rLHom) ≫ (rLHom ≫ R.toBase) := by
                  rw [Category.assoc]
              _ = yoneda.map (rep.snd rLHom) ≫ yoneda.map fL := by
                  rw [hrLHom]
              _ = yoneda.map (rep.snd rLHom ≫ fL) := (Functor.map_comp _ _ _).symm
          change p y = x
          rw [← Scheme.Hom.comp_apply, hsq, Scheme.Hom.comp_apply, hz,
            show fL = j₂ ≫ fx from rfl, Scheme.Hom.comp_apply]
          exact Scheme.fromSpecResidueField_apply x (j₂ l)
        refine ⟨Y, f, y, ?_, hp', hyx⟩
        haveI : IsIso g'.hom.right := hg'iso
        let fstW : AW.obj.obj (op π.U) := pt AW.obj obj.fst
        let mL : AlgSpace.ofScheme.obj π.U ⟶ AW :=
          (AlgSpace.homFromSchemeEquiv π.U AW).symm fstW
        have hmL : AlgSpace.homFromSchemeEquiv π.U AW mL = fstW :=
          Equiv.apply_symm_apply _ _
        have hLg : mL ≫ gℓ = AlgSpace.ofScheme.map p ≫ ℓ := by
          apply (AlgSpace.homFromSchemeEquiv π.U AB).injective
          calc AlgSpace.homFromSchemeEquiv π.U AB (mL ≫ gℓ)
              = gℓ.hom.app (op π.U) (AlgSpace.homFromSchemeEquiv π.U AW mL) :=
                AlgSpace.homFromSchemeEquiv_postcomp π.U mL gℓ
            _ = gℓ.hom.app (op π.U) fstW := by rw [hmL]
            _ = AB.obj.map p.op w' := hkey
            _ = AlgSpace.homFromSchemeEquiv π.U AB (AlgSpace.ofScheme.map p ≫ ℓ) := by
                rw [AlgSpace.homFromSchemeEquiv_precomp p AB ℓ,
                  AlgSpace.homFromSchemeEquiv_apply, ← hw'def]
        have f₀w : ℓ ≫ X.obj.hom = (AlgSpace.ofScheme.map U.hom ≫ φ) ≫ D.map f₀.hom.right :=
          f₀.hom.w
        have g'w : gℓ ≫ X.obj.hom = W.obj.hom ≫ D.map g'.hom.right :=
          g'.hom.w
        let hright : n ⟶ W.obj.right := f₀.hom.right ≫ CategoryTheory.inv g'.hom.right
        have mw : mL ≫ W.obj.hom = (AlgSpace.ofScheme.map Y.hom ≫ φ) ≫ D.map hright := by
          have hcomp : D.map hright
              = D.map f₀.hom.right ≫ CategoryTheory.inv (D.map g'.hom.right) :=
            (Functor.map_comp D f₀.hom.right (CategoryTheory.inv g'.hom.right)).trans
              (congrArg (D.map f₀.hom.right ≫ ·) (Functor.map_inv D g'.hom.right))
          have hYhom : AlgSpace.ofScheme.map Y.hom
              = AlgSpace.ofScheme.map p ≫ AlgSpace.ofScheme.map U.hom :=
            Functor.map_comp AlgSpace.ofScheme p U.hom
          rw [hcomp, hYhom]
          have hfin : AlgSpace.ofScheme.map p ≫ ℓ ≫ X.obj.hom ≫ CategoryTheory.inv (D.map g'.hom.right) =
              (AlgSpace.ofScheme.map p ≫ AlgSpace.ofScheme.map U.hom ≫ φ) ≫
                (D.map f₀.hom.right ≫ CategoryTheory.inv (D.map g'.hom.right)) := by
            have e1 : ℓ ≫ (X.obj.hom ≫ CategoryTheory.inv (D.map g'.hom.right)) =
                (AlgSpace.ofScheme.map U.hom ≫ φ) ≫
                  (D.map f₀.hom.right ≫ CategoryTheory.inv (D.map g'.hom.right)) :=
              (Category.assoc ℓ X.obj.hom _).symm.trans
                ((congrArg (· ≫ CategoryTheory.inv (D.map g'.hom.right)) f₀w).trans
                  (Category.assoc _ _ _))
            have e2 : AlgSpace.ofScheme.map p ≫
                  (ℓ ≫ (X.obj.hom ≫ CategoryTheory.inv (D.map g'.hom.right))) =
                AlgSpace.ofScheme.map p ≫ ((AlgSpace.ofScheme.map U.hom ≫ φ) ≫
                  (D.map f₀.hom.right ≫ CategoryTheory.inv (D.map g'.hom.right))) :=
              congrArg (AlgSpace.ofScheme.map p ≫ ·) e1
            rw [show AlgSpace.ofScheme.map p ≫ ℓ ≫ X.obj.hom ≫
                  CategoryTheory.inv (D.map g'.hom.right) =
                AlgSpace.ofScheme.map p ≫
                  (ℓ ≫ (X.obj.hom ≫ CategoryTheory.inv (D.map g'.hom.right))) from rfl, e2]
            exact (Category.assoc (AlgSpace.ofScheme.map p)
              (AlgSpace.ofScheme.map U.hom ≫ φ)
              (D.map f₀.hom.right ≫ CategoryTheory.inv (D.map g'.hom.right))).symm
          have hg'i : mL ≫ W.obj.hom ≫ D.map g'.hom.right =
              AlgSpace.ofScheme.map p ≫ ℓ ≫ X.obj.hom :=
            calc mL ≫ W.obj.hom ≫ D.map g'.hom.right
                = mL ≫ (W.obj.hom ≫ D.map g'.hom.right) := rfl
              _ = mL ≫ (gℓ ≫ X.obj.hom) := congrArg (mL ≫ ·) g'w.symm
              _ = (mL ≫ gℓ) ≫ X.obj.hom := (Category.assoc _ _ _).symm
              _ = (AlgSpace.ofScheme.map p ≫ ℓ) ≫ X.obj.hom :=
                  congrArg (· ≫ X.obj.hom) hLg
              _ = AlgSpace.ofScheme.map p ≫ ℓ ≫ X.obj.hom := Category.assoc _ _ _
          have hkey2 : mL ≫ W.obj.hom =
              AlgSpace.ofScheme.map p ≫ ℓ ≫ X.obj.hom ≫ CategoryTheory.inv (D.map g'.hom.right) := by
            haveI : IsIso (D.map g'.hom.right) := inferInstance
            have hcancel : (mL ≫ W.obj.hom) ≫ D.map g'.hom.right =
                (AlgSpace.ofScheme.map p ≫ ℓ ≫ X.obj.hom ≫
                  CategoryTheory.inv (D.map g'.hom.right)) ≫ D.map g'.hom.right := by
              refine (Category.assoc mL W.obj.hom _).trans ?_
              rw [hg'i]
              have sub2 : (X.obj.hom ≫ CategoryTheory.inv (D.map g'.hom.right)) ≫
                    D.map g'.hom.right = X.obj.hom :=
                (Category.assoc _ _ _).trans
                  ((congrArg (X.obj.hom ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))
              have s5 : (ℓ ≫ (X.obj.hom ≫ CategoryTheory.inv (D.map g'.hom.right))) ≫
                    D.map g'.hom.right = ℓ ≫ X.obj.hom :=
                (Category.assoc _ _ _).trans (congrArg (ℓ ≫ ·) sub2)
              exact ((Category.assoc _ _ _).trans
                (congrArg (AlgSpace.ofScheme.map p ≫ ·) s5)).symm
            exact (cancel_mono (D.map g'.hom.right)).mp hcancel
          rw [hkey2]
          exact hfin
        let h : F.obj Y ⟶ W := ObjectProperty.homMk {
          left := mL
          right := hright
          w := mw }
        have hh : h ≫ g' = F.map f ≫ f₀ := by
          apply ObjectProperty.hom_ext
          apply Comma.hom_ext
          · change mL ≫ gℓ = AlgSpace.ofScheme.map p ≫ ℓ
            exact hLg
          · have e1 : (h ≫ g').hom.right = hright ≫ g'.hom.right := rfl
            have e2 : (F.map f ≫ f₀).hom.right = 𝟙 n ≫ f₀.hom.right := rfl
            have e4 : hright ≫ g'.hom.right = f₀.hom.right := by
              have e5 : hright ≫ g'.hom.right
                  = (f₀.hom.right ≫ CategoryTheory.inv g'.hom.right) ≫ g'.hom.right := rfl
              rw [e5, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
            rw [e1, e2, show 𝟙 n ≫ f₀.hom.right = f₀.hom.right from Category.id_comp _, e4]
        exact ⟨W, h, g', hg', hh⟩
      exact hbase
    | top X =>
      intro U f₀
      rw [Sieve.pullback_top, Sieve.functorPullback_top]
      exact (AlgebraicGeometry.Scheme.smallEtaleTopology T).top_mem U
    | pullback X S hS Y f ih =>
      intro U f₀
      rw [← Sieve.pullback_comp]
      exact ih U (f₀ ≫ f)
    | transitive X S R hS hR ihS ihR =>
      intro U f₀
      refine (AlgebraicGeometry.Scheme.smallEtaleTopology T).transitive (ihS U f₀) _ ?_
      intro Z g hgZ
      have hgS : S (F.map g ≫ f₀) := hgZ
      have h1 := ihR hgS Z (𝟙 (F.obj Z))
      rw [Sieve.pullback_id] at h1
      rw [← Sieve.functorPullback_pullback, ← Sieve.pullback_comp]
      exact h1
  rw [SimplicialSpaceEtaleSite.topology_eq] at hS
  have hS' : Precoverage.Saturate (SimplicialSpaceEtaleSite.precoverage D) (F.obj U) S := hS
  have hmain := key (F.obj U) S hS' U (𝟙 (F.obj U))
  rwa [Sieve.pullback_id] at hmain

end HodgeAtoms.Stack
