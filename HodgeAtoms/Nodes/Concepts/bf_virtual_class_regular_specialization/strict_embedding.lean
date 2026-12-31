module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.realized_frame
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_square

public section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans TensorProduct
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack
open HomologicalComplex HodgeAtoms.SchemeEtaleZariski

set_option quotPrecheck false in
local notation "TopChart" S =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj ⊤


set_option backward.isDefEq.respectTransparency false in
/-- A strict comparison with the native conormal differential gives
the stabilized affine cone test for the chosen frame. -/
theorem regularSpecialization_strictEmbedding
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (atlas : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [IsClosedImmersion c.i] [IsAffine c.U] [IsAffine c.P]
    (hI : (c.i.conormal.obj).IsQuasicoherent) (Ω : QuasicoherentSheaf c.U)
    (diff : c.i.conormal.obj ⟶ Ω.obj) (hd : IsChartCotangentDifferential hS atlas c Ω.obj diff)
    {J C H : c.U.Modules} (a : C ≅ J) (f : C ⟶ H)
    (hC : C.IsQuasicoherent) (hH : H.IsQuasicoherent)
    (iC : Γ(C, ⊤) ≃ₗ[Γ(c.U, ⊤)] Γ(c.i.conormal.obj, ⊤))
    (iH : Γ(H, ⊤) ≃ₗ[Γ(c.U, ⊤)] Γ(Ω.obj, ⊤))
    (hi : ∀ x, iH (f.val.app (op ⊤) x) = diff.val.app (op ⊤) (iC x))
    (P : DifferentialStackModules X ⥤ DifferentialStackModules (schemeStack c.U))
    {N₀ N : StackFiniteLocallyFreeModule X} (g : N₀.carrier ⟶ N.carrier) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject c).object
    let V := op (Over.mk (𝟙 Z))
    let D := SheafOfModules.restrictScalars (structureSheafComparison X).hom
    let L := fun M => D.obj (stackFiniteLocallyFree_toEtale M)
    let j := Functor.elementsMk Z.V.obj (op c.U) (𝟙 c.U)
    let G := Sheaf.moduleDirectImage.{1} (etaleZariskiRingedToposMorphism c.U)
    let W₀ := op (AsSmall.up.obj (⊤ : c.U.Opens))
    let F := normalChartEtaleModule c.U
    let M := F.obj C
    let E := F.obj H
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism c.U))
    ∀ (k : R.obj.obj (op Z) ≃+* Γ(c.U, ⊤))
      (_ : ∀ M : StackFiniteLocallyFreeModule X,
        ∃ e : (L M).val.obj (op Z) ≃+ M.carrier.val.obj (op c.point),
          (∀ (r : R.obj.obj (op Z)) x, e (r • x) = k r • e x) ∧
          ∀ t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier Z),
            e (stackFiniteLocallyFree_toEtaleSection M (op Z) t) = t.1 j)
      (σ : ∀ W : DifferentialStackModules X, W.val.obj (op Z) → (P.obj W).val.obj (op (TopChart c.U)))
      (_ : ∀ (W : DifferentialStackModules X), SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) W →
        (P.obj W).IsQuasicoherent ∧ ∃ V₁ : c.U.Modules,
        Scheme.Modules.isFiniteLocallyFree c.U V₁ ∧ Module.Finite Γ(c.U, ⊤) Γ(V₁, ⊤) ∧
        Module.Projective Γ(c.U, ⊤) Γ(V₁, ⊤) ∧
        Nonempty (uliftModulePresheaf.{1} c.U.ringCatSheaf.obj V₁.val ≅ schemeEtaleZariskiModulePresheaf c.U (P.obj W)))
      (_ : ∀ (W : DifferentialStackModules X) (V₁ : c.U.Modules)
        (bV : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj V₁.val ≅ schemeEtaleZariskiModulePresheaf c.U (P.obj W)),
        ∃ l : W.val.obj (op Z) ≃+ Γ(V₁, ⊤),
          (∀ (r : R.obj.obj (op Z)) x, l (r • x) = k r • l x) ∧
          ∀ x, cast (etaleZariskiDirectImage_obj_eq_top c.U (P.obj W) ⊤)
            (bV.hom.app (op ⊤) (ULift.up (l x))) = σ W x)
      {Y Y₀ : SheafOfModules.{1} (ringCatSheaf R)} (d : Y ⟶ Y₀)
      (b : L N ≅ Y.dual) (b₀ : L N₀ ≅ Y₀.dual)
      (_ : D.map (stackFiniteLocallyFree_toEtaleMap g) ≫ b.hom =
        b₀.hom ≫ (MonoidalClosed.pre d).app (SheafOfModules.unit (ringCatSheaf R)))
      {n m : ℕ}
      (ι : Fin n → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ Y.over Z))
      (π : Fin n → (Y.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z)))
      (_ : ∑ i, π i ≫ ι i = 𝟙 _)
      (ι₀ : Fin m → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ Y₀.over Z))
      (π₀ : Fin m → (Y₀.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z)))
      (_ : ∑ i, π₀ i ≫ ι₀ i = 𝟙 _)
      (t : Fin n → Y.val.obj (op Z))
      (t₀ : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z))
      (s : Fin n → N.carrier.val.obj (op c.point))
      (_ : ∀ i, (ι i).val.app V (1 : R.obj.obj (op Z)) = t i)
      (_ : ∀ i h, evaluateSheafDualSection R Y Z (t h)
          (b.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection N (op Z) (t₀ i))) =
        (π i).val.app V ((ι h).val.app V (1 : R.obj.obj (op Z))))
      (_ : ∀ i, (t₀ i).1 j = s i)
      (w : Fin n → Γ(c.i.conormal.obj, ⊤)) (q : Fin n → Γ(C, ⊤)) (_ : ∀ i, iC (q i) = w i)
      (_ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) Y)
      (_ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) Y₀)
      {T : DifferentialStackModules (schemeStack c.U)} (γ : P.obj Y ⟶ T) (bT : T ≅ M)
      (r : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf c.U T)
      (rM : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf c.U M)
      (_ : isChartEtaleModuleComparison c.U J M rM (F.map a.inv))
      (_ : ∀ z : Γ(J, ⊤), (G.map bT.hom).val.app W₀ (r.hom.app (op ⊤) (ULift.up z)) =
        rM.hom.app (op ⊤) (ULift.up z))
      (δ : P.obj Y ⟶ P.obj Y₀)
      (_ : ∀ x, σ Y₀ (d.val.app (op Z) x) =
        δ.val.app (op (TopChart c.U)) (σ Y x))
      (v : P.obj Y₀ ⟶ E) (hw : (γ ≫ bT.hom) ≫ F.map f = δ ≫ v)
    (_ : IsIso (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
      (by decide) (γ ≫ bT.hom) v hw) 0))
    (_ : Epi (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
      (by decide) (γ ≫ bT.hom) v hw) (-1))),
      (∀ i, γ.val.app (op (TopChart c.U))
        (σ Y (t i)) =
        (uD.hom.app T).hom.app W₀ (r.hom.app (op ⊤) (ULift.up (a.hom.val.app (op ⊤) (q i))))) →
    ∃ (A₁ B₁ : c.U.Modules),
      Module.Finite Γ(c.U, ⊤) Γ(A₁, ⊤) ∧ Module.Projective Γ(c.U, ⊤) Γ(A₁, ⊤) ∧
      Module.Finite Γ(c.U, ⊤) Γ(B₁, ⊤) ∧ Module.Projective Γ(c.U, ⊤) Γ(B₁, ⊤) ∧
    let A := Γ(A₁, ⊤)
    let B := Γ(B₁, ⊤)
    ∃ (l : N.carrier.val.obj (op c.point) ≃ₗ[Γ(c.U, ⊤)] Module.Dual Γ(c.U, ⊤) A)
      (δ : A →ₗ[Γ(c.U, ⊤)] B) (u : A →ₗ[Γ(c.U, ⊤)] Γ(c.i.conormal.obj, ⊤))
      (x₀ : Fin n → A),
      (∀ x, ∑ i, l (s i) x • x₀ i = x) ∧ (∀ i, w i = u (x₀ i)) ∧
    let P := Γ(c.P, ⊤)
    let I := c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩
    let R := P ⧸ I
    let D := Γ(Ω.obj, ⊤)
    ∃ k : R ≃+* Γ(c.U, ⊤), (∀ r, k (Ideal.Quotient.mk I r) = c.i.appTop r) ∧
      letI := Module.compHom A k.toRingHom
      letI := Module.compHom B k.toRingHom
      letI := Module.compHom D k.toRingHom
      ∃ (δ' : A →ₗ[R] B) (u' : A →ₗ[R] I.Cotangent) (e : I.Cotangent ≃+ Γ(c.i.conormal.obj, ⊤)),
        (∀ x, δ' x = δ x) ∧ (∀ x, e (u' x) = u x) ∧
        ∃ (σ : D →ₗ[R] B × I.Cotangent)
          (F : SymmetricAlgebra R (A × D) →ₐ[R] (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded)),
          Function.Surjective F ∧
          (∀ x, F (SymmetricAlgebra.ι R (A × D) x) =
            SymmetricAlgebra.ι R B ((δ'.prod u').coprod σ x).1 ⊗ₜ[R] (1 : I.AssociatedGraded) +
            (1 : SymmetricAlgebra R B) ⊗ₜ[R] Ideal.AssociatedGraded.ofCotangent I
              ((δ'.prod u').coprod σ x).2) ∧
          (∃ (j₀ : N₀.carrier.val.obj (op c.point) ≃ₗ[Γ(c.U, ⊤)] Module.Dual Γ(c.U, ⊤) B)
            (a₁ : SmoothAtlas S.toSchPseudofunctor) (d₁ : c.i.conormal.obj ⟶ Ω.obj)
            (g₁ : B × I.Cotangent →ₗ[R] D),
            IsChartCotangentDifferential hS a₁ c Ω.obj d₁ ∧
            (∀ x : I, e (I.toCotangent x) =
              Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
                (c.i.pullbackSections c.i.ker.sheaf ⊤ (c.i.ker.sectionMk x.val
                  ((Scheme.IdealSheafData.sections_eq_ideal c.i.ker ⟨⊤, isAffineOpen_top c.P⟩).ge x.property)))) ∧
            Function.Surjective ((δ'.prod u').coprod σ) ∧
            (∀ t x, l (g.val.app (op c.point) t) x = j₀ t (δ' x)) ∧
            (∀ x, g₁ (δ' x, u' x) = 0) ∧ g₁.comp σ = LinearMap.id ∧
            ∀ y, g₁ (0, y) = -Scheme.Modules.Hom.app d₁ ⊤ (e y)) ∧
          ∀ {x : X.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ c.point) [IsAffine x.base],
            letI := (φ.base.appTop.hom.comp k.toRingHom).toAlgebra
            ∃ E : N.carrier.val.obj (op x) ≃+ (A →ₗ[R] Γ(x.base, ⊤)),
              (∀ (m : N.carrier.val.obj (op c.point)) (r : Γ(x.base, ⊤)) y,
                E (r • (show N.carrier.val.obj (op x) from N.carrier.val.map φ.op m)) y =
                  r * φ.base.appTop (l m y)) ∧
              ∀ (m : N.carrier.val.obj (op x)) (q : D →ₗ[R] Γ(x.base, ⊤)),
                ConePointEquationAt c w g s φ m ↔
                ∃ h : (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded) →ₐ[R] Γ(x.base, ⊤),
                  h.comp F = SymmetricAlgebra.lift ((-E m).coprod q) := by
  refine fun k hk σ models coords Y Y₀ d b b₀ hg n m ι π h ι₀ π₀ h₀ t t₀ s
    ht hu hs w q hq hY hY₀ T γ bT r rM hrM hbt δ hδ v hw hzero hneg hval => ?_
  obtain ⟨A₁, B₁, fa, pa, fb, pb, l, j, hl, hj, δ', u', v', hd', hw', hc, he, hinj, hon⟩ :=
    regularSpecialization_chartSquare c P d a f hC hH k σ models coords
      hY hY₀ γ bT r rM hrM hbt δ hδ v hw hzero hneg t q hval
  refine regularSpecialization_realizedFrame hS atlas c hI Ω diff hd g k hk d b b₀ hg
    ι π h ι₀ π₀ h₀ t t₀ s ht hu hs w ?_
  refine ⟨A₁, B₁, fa, pa, fb, pb, l, j, hl, hj, δ', iC.toLinearMap.comp u', iH.toLinearMap.comp v',
    hd', fun i => (hq i).symm.trans (congrArg iC (hw' i)), ?_, ?_, ?_, ?_⟩
  · exact fun x => (congrArg iH (hc x)).trans (hi _)
  · intro y hy
    obtain ⟨z, rfl⟩ := iC.surjective y
    obtain ⟨x, hx, hx'⟩ := he z (iH.injective ((hi z).trans (hy.trans (map_zero iH).symm)))
    exact ⟨x, hx, congrArg iC hx'⟩
  · rintro z ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := iC.surjective y
    exact hinj z ⟨x, iH.injective ((hi x).trans hy)⟩
  · intro y
    obtain ⟨z, rfl⟩ := iH.surjective y
    obtain ⟨x, a', ha'⟩ := hon z
    exact ⟨x, iC a', (hi a').symm.trans ((congrArg iH ha').trans (map_sub iH _ _))⟩

end HodgeAtoms.Stack
