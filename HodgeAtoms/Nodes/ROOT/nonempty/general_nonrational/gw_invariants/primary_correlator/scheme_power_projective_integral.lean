module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.canonical_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- For a smooth connected projective complex variety `Y` and `n : ℕ`, the `n`-fold fiber product
`Y^n` over `Spec ℂ` is integral, locally Noetherian, projective, locally of finite type,
separated, and quasi-compact over `Spec ℂ`. -/
@[blueprint "scheme_power_projective_integral"]
theorem schemePower_projective_integral (Y : SmoothProjectiveComplexVariety) (n : ℕ) :
    AlgebraicGeometry.IsIntegral (schemePower Y.over n).left ∧
      IsLocallyNoetherian (schemePower Y.over n).left ∧
      IsProjective (schemePower Y.over n).hom ∧
      LocallyOfFiniteType (schemePower Y.over n).hom ∧
      IsSeparated (schemePower Y.over n).hom ∧
      QuasiCompact (schemePower Y.over n).hom := by
  open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry in
  let S : Scheme.{0} := Spec (CommRingCat.of ℂ)
  have hSpec_proj : IsProjective (𝟙 S) := by
    let A := MvPolynomial (Fin 1) (ULift.{0} ℤ)
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 1) (ULift.{0} ℤ)
    let _ := MvPolynomial.gradedAlgebra (σ := Fin 1) (R := ULift.{0} ℤ)
    let f : A →+* S.presheaf.obj (Opposite.op ⊤) :=
      MvPolynomial.eval₂Hom (((Int.castRingHom _).comp ULift.ringEquiv.toRingHom))
        (fun _ => 1)
    have hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤ := by
      apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
      have hX : MvPolynomial.X (0 : Fin 1) ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal :=
        HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (by decide : 0 < (1 : ℕ))
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 1))
      have h := Ideal.mem_map_of_mem f hX
      have hfX : f (MvPolynomial.X (0 : Fin 1)) = 1 :=
        MvPolynomial.eval₂Hom_X' _ _ _
      rw [hfX] at h
      exact h
    let j := AlgebraicGeometry.Proj.fromOfGlobalSections 𝒜 f hf
    let k : S ⟶ ProjectiveSpace (Fin 1) S :=
      pullback.lift (𝟙 S) j (by simp)
    have hk : k ≫ ProjectiveSpace.toBase (Fin 1) S = 𝟙 S :=
      pullback.lift_fst _ _ _
    have : IsClosedImmersion (k ≫ ProjectiveSpace.toBase (Fin 1) S) := by
      rw [hk]; infer_instance
    have : IsClosedImmersion k :=
      IsClosedImmersion.of_comp k (ProjectiveSpace.toBase (Fin 1) S)
    exact ⟨⟨{ ambientDimension := 0, immersion := k, immersion_toBase := hk }⟩⟩
  have hproj_iso : ∀ {X₁ X₂ : Over S}, (X₁ ≅ X₂) → IsProjective X₁.hom → IsProjective X₂.hom := by
    intro X₁ X₂ e h₁
    obtain ⟨P⟩ := h₁.nonempty_presentation
    let _ := P.isClosedImmersion
    refine ⟨⟨{
      ambientDimension := P.ambientDimension
      immersion := e.inv.left ≫ P.immersion
      immersion_toBase := by
        rw [Category.assoc, P.immersion_toBase]
        exact Over.w e.inv
    }⟩⟩
  have hproj_pullback : ∀ {X₁ X₂ : Scheme.{0}} (f : X₁ ⟶ S) (g : X₂ ⟶ S),
      IsProjective f → IsProjective g → IsProjective (pullback.fst f g ≫ f) := by
    intro X₁ X₂ f g hf hg
    obtain ⟨P₁⟩ := hf.nonempty_presentation
    obtain ⟨P₂⟩ := hg.nonempty_presentation
    let _ := P₁.isClosedImmersion
    let _ := P₂.isClosedImmersion
    let a := P₁.ambientDimension
    let b := P₂.ambientDimension
    let d := a * b + a + b
    have hd : (a + 1) * (b + 1) = d + 1 := by dsimp [d]; ring
    let ι₁ := Fin (a + 1)
    let ι₂ := Fin (b + 1)
    let ι := Fin (d + 1)
    let D₁ := (FiniteLocallyFreeSheaf.toQuasicoherent S).obj (FiniteLocallyFreeSheaf.free S ι₁).dual
    let D₂ := (FiniteLocallyFreeSheaf.toQuasicoherent S).obj (FiniteLocallyFreeSheaf.free S ι₂).dual
    let D := (FiniteLocallyFreeSheaf.toQuasicoherent S).obj (FiniteLocallyFreeSheaf.free S ι).dual
    let F₁ : S.Modules := D₁.obj
    let F₂ : S.Modules := D₂.obj
    let F : S.Modules := D.obj
    have : F₁.IsQuasicoherent := D₁.property
    have : F₂.IsQuasicoherent := D₂.property
    have : F.IsQuasicoherent := D.property
    have : SheafOfModules.IsFiniteType.{0} F₁ :=
      FiniteLocallyFreeSheaf.instIsFiniteTypeOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree
        (FiniteLocallyFreeSheaf.free S ι₁).dual
    have : SheafOfModules.IsFiniteType.{0} F₂ :=
      FiniteLocallyFreeSheaf.instIsFiniteTypeOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree
        (FiniteLocallyFreeSheaf.free S ι₂).dual
    let c₁ := canonicalProjectiveSpaceBundleComparison ι₁ S
    let c₂ := canonicalProjectiveSpaceBundleComparison ι₂ S
    let c := canonicalProjectiveSpaceBundleComparison ι S
    let i₁ : X₁ ⟶ F₁.projectiveBundle := P₁.immersion ≫ c₁.hom.left
    let i₂ : X₂ ⟶ F₂.projectiveBundle := P₂.immersion ≫ c₂.hom.left
    have hc₁ : c₁.hom.left ≫ F₁.projectiveBundleπ = ProjectiveSpace.toBase ι₁ S := Over.w c₁.hom
    have hc₂ : c₂.hom.left ≫ F₂.projectiveBundleπ = ProjectiveSpace.toBase ι₂ S := Over.w c₂.hom
    have hc : c.inv.left ≫ ProjectiveSpace.toBase ι S = F.projectiveBundleπ := Over.w c.inv
    have hi₁ : i₁ ≫ F₁.projectiveBundleπ = f := by
      dsimp [i₁]
      rw [Category.assoc, hc₁, P₁.immersion_toBase]
    have hi₂ : i₂ ≫ F₂.projectiveBundleπ = g := by
      dsimp [i₂]
      rw [Category.assoc, hc₂, P₂.immersion_toBase]
    have : IsIso c₁.hom.left := ⟨c₁.inv.left, congrArg CommaMorphism.left c₁.hom_inv_id,
      congrArg CommaMorphism.left c₁.inv_hom_id⟩
    have : IsIso c₂.hom.left := ⟨c₂.inv.left, congrArg CommaMorphism.left c₂.hom_inv_id,
      congrArg CommaMorphism.left c₂.inv_hom_id⟩
    have : IsIso c.inv.left := ⟨c.hom.left, congrArg CommaMorphism.left c.inv_hom_id,
      congrArg CommaMorphism.left c.hom_inv_id⟩
    have : IsClosedImmersion i₁ := inferInstance
    have : IsClosedImmersion i₂ := inferInstance
    let m₁ : pullback f g ⟶ pullback f F₂.projectiveBundleπ :=
      pullback.lift (pullback.fst f g) (pullback.snd f g ≫ i₂)
        (by rw [Category.assoc, hi₂, pullback.condition])
    have hm₁_pb : IsPullback m₁ (pullback.snd f g) (pullback.snd f F₂.projectiveBundleπ) i₂ := by
      refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f F₂.projectiveBundleπ)
      simpa [m₁, hi₂] using IsPullback.of_hasPullback f g
    have : IsClosedImmersion m₁ := MorphismProperty.of_isPullback hm₁_pb.flip inferInstance
    let m₂ : pullback f F₂.projectiveBundleπ ⟶ pullback F₁.projectiveBundleπ F₂.projectiveBundleπ :=
      pullback.lift (pullback.fst f F₂.projectiveBundleπ ≫ i₁) (pullback.snd f F₂.projectiveBundleπ)
        (by rw [Category.assoc, hi₁, pullback.condition])
    have hm₂_pb : IsPullback m₂ (pullback.fst f F₂.projectiveBundleπ)
        (pullback.fst F₁.projectiveBundleπ F₂.projectiveBundleπ) i₁ := by
      refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback F₁.projectiveBundleπ F₂.projectiveBundleπ).flip
      simpa [m₂, hi₁] using (IsPullback.of_hasPullback f F₂.projectiveBundleπ).flip
    have : IsClosedImmersion m₂ := MorphismProperty.of_isPullback hm₂_pb.flip inferInstance
    let seg := relativeSegreEmbedding S F₁ F₂
    have : IsClosedImmersion seg.val := seg.property.1
    let d₁ := TauCeti.SheafOfModules.dualFreeIso (R := S.sheaf) ι₁
    let d₂ := TauCeti.SheafOfModules.dualFreeIso (R := S.sheaf) ι₂
    let d₀ := TauCeti.SheafOfModules.dualFreeIso (R := S.sheaf) ι
    let eFin : ι₁ × ι₂ ≃ ι := finProdFinEquiv.trans (finCongr hd)
    let F₁₂ : S.Modules := F₁ ⊗ F₂
    let φ : F₁₂ ≅ (Scheme.Modules.pullback (𝟙 S)).obj F :=
      (MonoidalCategory.tensorIso d₁ d₂) ≪≫
        TauCeti.SheafOfModules.freeTensorFreeIso (R := S.sheaf) ι₁ ι₂ ≪≫
        SheafOfModules.freeCongr eFin ≪≫
        d₀.symm ≪≫
        ((Scheme.Modules.pullbackId S).app F).symm
    let data := existsUnique_projectiveBundleBaseChange_chartCanonical (𝟙 S) F F₁₂ φ
    let eBC := Classical.choose (Classical.choose_spec data)
    have heBC : eBC.hom ≫ pullback.snd F.projectiveBundleπ (𝟙 S) = F₁₂.projectiveBundleπ :=
      (Classical.choose_spec (Classical.choose_spec data)).1.1
    let projIso : F₁₂.projectiveBundle ⟶ F.projectiveBundle :=
      eBC.hom ≫ pullback.fst F.projectiveBundleπ (𝟙 S)
    have : IsIso (pullback.fst F.projectiveBundleπ (𝟙 S)) := inferInstance
    have : IsIso projIso := inferInstance
    have hprojIso : projIso ≫ F.projectiveBundleπ = F₁₂.projectiveBundleπ := by
      dsimp [projIso]
      rw [Category.assoc, pullback.condition, Category.comp_id, heBC]
    let emb : pullback f g ⟶ ProjectiveSpace ι S :=
      m₁ ≫ m₂ ≫ seg.val ≫ projIso ≫ c.inv.left
    have hemb : emb ≫ ProjectiveSpace.toBase ι S = pullback.fst f g ≫ f := by
      calc emb ≫ ProjectiveSpace.toBase ι S
          = m₁ ≫ m₂ ≫ seg.val ≫ projIso ≫ (c.inv.left ≫ ProjectiveSpace.toBase ι S) := by
            simp only [emb, Category.assoc]
        _ = m₁ ≫ m₂ ≫ seg.val ≫ (projIso ≫ F.projectiveBundleπ) := by rw [hc]
        _ = m₁ ≫ m₂ ≫ (seg.val ≫ F₁₂.projectiveBundleπ) := by rw [hprojIso]
        _ = m₁ ≫ (m₂ ≫ pullback.fst F₁.projectiveBundleπ F₂.projectiveBundleπ) ≫
              F₁.projectiveBundleπ := by
            rw [seg.property.2, Category.assoc]
        _ = m₁ ≫ (pullback.fst f F₂.projectiveBundleπ ≫ i₁) ≫ F₁.projectiveBundleπ := by
            rw [pullback.lift_fst]
        _ = (m₁ ≫ pullback.fst f F₂.projectiveBundleπ) ≫ f := by
            rw [Category.assoc, hi₁, Category.assoc]
        _ = pullback.fst f g ≫ f := by rw [pullback.lift_fst]
    exact ⟨⟨{ ambientDimension := d, immersion := emb, immersion_toBase := hemb }⟩⟩
  have hpower_zero : schemePower Y.over 0 ≅ Over.mk (𝟙 S) := by
    refine Over.isoMk ?_ ?_
    · exact {
        hom := WidePullback.base (fun _ : Fin 0 => Y.over.hom)
        inv := WidePullback.lift (𝟙 S) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
        hom_inv_id := by
          dsimp only [schemePower, Over.mk_left]
          apply WidePullback.hom_ext
          · intro i; exact Fin.elim0 i
          · rw [Category.assoc, WidePullback.lift_base, Category.comp_id, Category.id_comp]
        inv_hom_id := by
          dsimp only [schemePower, Over.mk_left]
          rw [WidePullback.lift_base]
      }
    · simp [schemePower]
  have hpower_succ : ∀ k : ℕ,
      schemePower Y.over (k + 1) ≅
        Over.mk (pullback.fst (schemePower Y.over k).hom Y.over.hom ≫ (schemePower Y.over k).hom) := by
    intro k
    let f : ∀ (m : ℕ), Fin m → (Y.over.left ⟶ S) := fun _ _ => Y.over.hom
    let fk : widePullback S (fun _ : Fin k => Y.over.left) (f k) ⟶ S := WidePullback.base (f k)
    let e : widePullback S (fun _ : Fin (k + 1) => Y.over.left) (f (k + 1)) ≅
        pullback fk Y.over.hom := {
      hom := pullback.lift
        (WidePullback.lift (WidePullback.base (f (k + 1)))
          (fun i => WidePullback.π (f (k + 1)) i.castSucc)
          (fun i => WidePullback.π_arrow (f (k + 1)) i.castSucc))
        (WidePullback.π (f (k + 1)) (Fin.last k))
        (by rw [WidePullback.lift_base, WidePullback.π_arrow])
      inv := WidePullback.lift
        (pullback.fst fk Y.over.hom ≫ fk)
        (Fin.lastCases (pullback.snd fk Y.over.hom)
          (fun i => pullback.fst fk Y.over.hom ≫ WidePullback.π (f k) i))
        (by
          intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa [f] using pullback.condition.symm
          · intro j
            rw [Fin.lastCases_castSucc, Category.assoc]
            exact congrArg (pullback.fst fk Y.over.hom ≫ ·) (WidePullback.π_arrow (f k) j))
      hom_inv_id := by
        apply WidePullback.hom_ext
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · rw [Category.assoc, WidePullback.lift_π, Fin.lastCases_last, pullback.lift_snd,
              Category.id_comp]
          · intro j
            rw [Category.assoc, WidePullback.lift_π, Fin.lastCases_castSucc,
              ← Category.assoc, pullback.lift_fst, WidePullback.lift_π, Category.id_comp]
        · rw [Category.assoc, WidePullback.lift_base (f (k + 1)), ← Category.assoc,
            pullback.lift_fst]
          dsimp only [fk]
          rw [WidePullback.lift_base (f k), Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
          apply WidePullback.hom_ext
          · intro j
            rw [Category.assoc, WidePullback.lift_π, WidePullback.lift_π, Fin.lastCases_castSucc]
          · rw [Category.assoc, WidePullback.lift_base (f k), WidePullback.lift_base (f (k + 1))]
        · rw [Category.assoc, pullback.lift_snd, WidePullback.lift_π, Fin.lastCases_last,
            Category.id_comp]
    }
    exact Over.isoMk e (by
      change e.hom ≫ pullback.fst fk Y.over.hom ≫ fk = WidePullback.base (f (k + 1))
      rw [← Category.assoc, pullback.lift_fst, WidePullback.lift_base])
  have hproj_all : ∀ k : ℕ, IsProjective (schemePower Y.over k).hom := by
    intro k
    induction k with
    | zero => exact hproj_iso hpower_zero.symm hSpec_proj
    | succ k ih =>
      exact hproj_iso (hpower_succ k).symm (hproj_pullback _ _ ih inferInstance)
  have hgeomInt : GeometricallyIntegral Y.over.hom := by
    have : GeometricallyReduced Y.over.hom :=
      TauCeti.AlgebraicGeometry.Smooth.geometricallyReduced Y.over.hom
    have : GeometricallyIrreducible Y.over.hom := by
      have : Nonempty Y.scheme := inferInstance
      obtain ⟨y⟩ := ‹Nonempty Y.scheme›
      let j := Y.scheme.affineCover.idx y
      let V : Scheme.{0} := Y.scheme.affineCover.X j
      let fV : V ⟶ Y.scheme := Y.scheme.affineCover.f j
      have : IsOpenImmersion fV := inferInstance
      have : IsAffine V := inferInstance
      obtain ⟨v, _⟩ := Y.scheme.affineCover.covers y
      have : Nonempty V := ⟨v⟩
      have : PreirreducibleSpace V := ⟨fun s t hs ht hsn htn => by
        have hs' : IsOpen (fV '' s) := fV.isOpenEmbedding.isOpenMap s hs
        have ht' : IsOpen (fV '' t) := fV.isOpenEmbedding.isOpenMap t ht
        obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩⟩ :=
          (PreirreducibleSpace.isPreirreducible_univ (X := Y.scheme)) _ _ hs' ht'
            (by simpa using hsn.image fV) (by simpa using htn.image fV)
        have hba : b = a := fV.isOpenEmbedding.injective hab
        exact ⟨a, trivial, ha, hba ▸ hb⟩⟩
      have : IrreducibleSpace V :=
        { toPreirreducibleSpace := inferInstance, toNonempty := ‹Nonempty V› }
      let A : Type := Γ(V, ⊤)
      let fU : Spec (.of A) ⟶ Y.scheme := V.isoSpec.inv ≫ fV
      have : IsOpenImmersion fU := inferInstance
      have : IrreducibleSpace (PrimeSpectrum A) :=
        (V.isoSpec.hom.homeomorph).irreducibleSpace_iff.mp ‹IrreducibleSpace V›
      have : IsDominant fU :=
        ⟨fU.isOpenEmbedding.isOpen_range.dense ⟨fU (V.isoSpec.hom v), ⟨_, rfl⟩⟩⟩
      have : GeometricallyIrreducible (fU ≫ Y.over.hom) :=
        TauCeti.AlgebraicGeometry.geometricallyIrreducible_Spec_of_isSepClosed
          (g := fU ≫ Y.over.hom)
      exact TauCeti.AlgebraicGeometry.GeometricallyIrreducible.of_comp_isDominant fU Y.over.hom
    exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible Y.over.hom
  have hint_all : ∀ k : ℕ, AlgebraicGeometry.IsIntegral (schemePower Y.over k).left := by
    intro k
    induction k with
    | zero =>
      have e : (schemePower Y.over 0).left ≅ S := (Over.forget S).mapIso hpower_zero
      exact IsIntegral.of_isIso e.inv
    | succ k ih =>
      have : AlgebraicGeometry.IsIntegral (schemePower Y.over k).left := ih
      have : IsProjective (schemePower Y.over k).hom := hproj_all k
      have : AlgebraicGeometry.IsNoetherian (schemePower Y.over k).left :=
        isNoetherian_of_isProjective (schemePower Y.over k)
      have : AlgebraicGeometry.IsIntegral (pullback (schemePower Y.over k).hom Y.over.hom) := inferInstance
      have e : (schemePower Y.over (k + 1)).left ≅ pullback (schemePower Y.over k).hom Y.over.hom :=
        (Over.forget S).mapIso (hpower_succ k)
      exact IsIntegral.of_isIso e.inv
  have hproj : IsProjective (schemePower Y.over n).hom := hproj_all n
  have hint : AlgebraicGeometry.IsIntegral (schemePower Y.over n).left := hint_all n
  have hnoeth : AlgebraicGeometry.IsNoetherian (schemePower Y.over n).left :=
    isNoetherian_of_isProjective (schemePower Y.over n)
  exact ⟨hint, inferInstance, hproj, inferInstance, inferInstance, inferInstance⟩

end HodgeAtoms
