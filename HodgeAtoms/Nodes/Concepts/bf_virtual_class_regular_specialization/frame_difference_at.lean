module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_endpoint
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_dual_pair
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_contraction
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_sections
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.affine_frame
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_charts

public section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory HomologicalComplex
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

set_option quotPrecheck false in
local notation "TopChart" S =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj ⊤

open HomologicalComplex

theorem regularSpecialization_markedComposition
    {U : Scheme.{0}} {A M : DifferentialStackModules (schemeStack U)}
    {Y : Type 1} (s : Y → A.val.obj (op (TopChart U)))
    {M₁ J : U.Modules} (a : M₁ ≅ J) :
    let G := Sheaf.moduleDirectImage.{1} (etaleZariskiRingedToposMorphism U)
    let V := op (AsSmall.equiv.functor.obj (⊤ : U.Opens))
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
    ∀ (A₁ : U.Modules)
    (bA : uliftModulePresheaf.{1} U.ringCatSheaf.obj A₁.val ≅ schemeEtaleZariskiModulePresheaf U A)
    (t : uliftModulePresheaf.{1} U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf U M)
    (l : Y → Γ(A₁, ⊤))
    (_ : ∀ x, cast (etaleZariskiDirectImage_obj_eq_top U A ⊤) (bA.hom.app (op ⊤) (ULift.up (l x))) = s x)
    {n : ℕ} (e : Fin n → Y) (q : Fin n → Γ(M₁, ⊤))
    {T : DifferentialStackModules (schemeStack U)} (γ : A ⟶ T)
    (r : uliftModulePresheaf.{1} U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf U T),
    (∀ i, γ.val.app (op (TopChart U)) (s (e i)) =
      (uD.hom.app T).hom.app V (r.hom.app (op ⊤) (ULift.up (Scheme.Modules.Hom.app a.hom ⊤ (q i))))) →
    ∀ (f : A ⟶ M) (b : T ⟶ M) (_ : f = γ ≫ b)
      (_ : ∀ z : Γ(J, ⊤), (G.map b).val.app V (r.hom.app (op ⊤) (ULift.up z)) =
        t.hom.app (op ⊤) (ULift.up z))
      (u' : Γ(A₁, ⊤) →ₗ[Γ(U, ⊤)] Γ(J, ⊤))
      (_ : ∀ x y, (G.map f).val.app V (bA.hom.app (op ⊤) (ULift.up x)) =
        t.hom.app (op ⊤) (ULift.up y) → u' x = y),
      ∀ i, u' (l (e i)) = Scheme.Modules.Hom.app a.hom ⊤ (q i) := by
  intro G V uD A₁ bA t l el n e q T γ r hq f b hf hb u' hu i
  let x := bA.hom.app (op ⊤) (ULift.up (l (e i)))
  let y := Scheme.Modules.Hom.app a.hom ⊤ (q i)
  let z := r.hom.app (op ⊤) (ULift.up y)
  have hz := regularSpecialization_directValue U γ x (s (e i)) z (el (e i)) (hq i)
  apply hu
  rw [hf, G.map_comp]
  exact (congrArg ((G.map b).val.app V) hz).trans (hb y)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_frameLinear
    {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (c : RelativeConeEmbeddingChart p)
    [IsAffine c.U] [IsClosedImmersion c.i]
    {Y Y₀ : DifferentialStackModules X} (d : Y ⟶ Y₀)
    (hY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Y)
    (hY₀ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Y₀) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject c).object
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
    let RU := structureSheafCommRing (schemeStack c.U).toSchPseudofunctor
    let pull := Sheaf.modulePullback R RU (inducedEtaleRingedToposMorphism c.toSource hX hU)
    let trivialChart := ((schemeEtaleComparisonFunctor c.U).obj (Scheme.Etale.mk (𝟙 c.U))).object
    let opensSite := zariskiRestrictionSiteFunctor (schemeStack c.U).toSchPseudofunctor c.U trivialChart.v trivialChart.isEtale
    let T := opensSite.obj ⊤
    let V := op (AsSmall.equiv.functor.obj (⊤ : c.U.Opens))
    let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism c.U
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
    let J := (Scheme.Modules.pullback c.i).obj c.i.ker.sheaf
    let L := fun N => (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N)
    ∀ (pt : (sectionPairPresheaf c.toSource Z hX hU).obj (op T)),
    pt.1 = EtaleSiteHom.φ ((sliceChartFunctor hX Z).obj T).hom →
    ∀ {M M' : DifferentialStackModules (schemeStack c.U)}
      (a : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf c.U M)
      (a' : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf c.U M')
      (f : pull.obj Y ⟶ M) (g : pull.obj Y ⟶ M') (z : M' ≅ M)
      (_ : ∀ y : Γ(J, ⊤), ((Sheaf.moduleDirectImage eps).map z.hom).val.app V
        (a'.hom.app (op ⊤) (ULift.up y)) = a.hom.app (op ⊤) (ULift.up y))
      (k : pull.obj Y₀ ⟶ M) (_ : f - g ≫ z.hom = pull.map d ≫ k)
      {n m : ℕ} (e : Fin n → Y.val.obj (op Z)) (e' : Fin m → Y.val.obj (op Z))
      (w : Fin n → Γ(c.i.conormal.obj, ⊤)) (v : Fin m → Γ(c.i.conormal.obj, ⊤))
      (_ : ∀ i, f.val.app (op T) (etaleSectionPullbackPub c.toSource hX hU Y Z T pt (e i)) =
        (uD.hom.app M).hom.app V (a.hom.app (op ⊤) (ULift.up
          (Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.hom ⊤ (w i)))))
      (_ : ∀ i, g.val.app (op T) (etaleSectionPullbackPub c.toSource hX hU Y Z T pt (e' i)) =
        (uD.hom.app M').hom.app V (a'.hom.app (op ⊤) (ULift.up
          (Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.hom ⊤ (v i))))),
    ∃ (r : R.obj.obj (op Z) ≃+* Γ(c.U, ⊤)),
      (∀ N : StackFiniteLocallyFreeModule X,
        ∃ a : (L N).val.obj (op Z) ≃+ N.carrier.val.obj (op c.point),
          (∀ (s : R.obj.obj (op Z)) x, a (s • x) = r s • a x) ∧
          ∀ t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z),
            a (stackFiniteLocallyFree_toEtaleSection N (op Z) t) =
              t.1 (Functor.elementsMk Z.V.obj (op c.U) (𝟙 c.U))) ∧
      ∃ (A B : c.U.Modules),
        Module.Finite Γ(c.U, ⊤) Γ(A, ⊤) ∧ Module.Projective Γ(c.U, ⊤) Γ(A, ⊤) ∧
        Module.Finite Γ(c.U, ⊤) Γ(B, ⊤) ∧ Module.Projective Γ(c.U, ⊤) Γ(B, ⊤) ∧
      ∃ (α : Y.val.obj (op Z) ≃+ Γ(A, ⊤)) (β : Y₀.val.obj (op Z) ≃+ Γ(B, ⊤)),
        (∀ (s : R.obj.obj (op Z)) x, α (s • x) = r s • α x) ∧
        (∀ (s : R.obj.obj (op Z)) x, β (s • x) = r s • β x) ∧
      ∃ (D : Γ(A, ⊤) →ₗ[Γ(c.U, ⊤)] Γ(B, ⊤))
        (F G : Γ(A, ⊤) →ₗ[Γ(c.U, ⊤)] Γ(c.i.conormal.obj, ⊤))
        (K : Γ(B, ⊤) →ₗ[Γ(c.U, ⊤)] Γ(c.i.conormal.obj, ⊤)),
        (∀ x, D (α x) = β (d.val.app (op Z) x)) ∧
        (∀ i, F (α (e i)) = w i) ∧ (∀ i, G (α (e' i)) = v i) ∧
        ∀ x, F x - G x = K (D x) := by
  dsimp only
  intro pt hpt M M' a a' f g z hz k hk n m e e' w v hw' hv'
  let Z := (normalSheafChartEtaleObject c).object
  let pull := Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism c.toSource hX
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)))
  let J := (Scheme.Modules.pullback c.i).obj c.i.ker.sheaf
  refine (regularSpecialization_pulledSquare hX c pt hpt).elim fun R hr => ?_
  have hR := hr.1
  have model := hr.2.1
  have coord := hr.2.2.1
  have nat := hr.2.2.2
  refine (model Y hY).2.elim fun A ha => ha.2.2.2.elim fun aA => ?_
  refine (model Y₀ hY₀).2.elim fun B hb => hb.2.2.2.elim fun aB => ?_
  refine (coord Y A aA).elim fun α αh => (coord Y₀ B aB).elim fun β βh => ?_
  have hα' := αh.2
  have hβ' := βh.2
  refine (regularSpecialization_frameSectionMaps (U := c.U) (A := pull.obj Y) (B := pull.obj Y₀) (M := M) (V := A) (W := B) (J := J) aA aB a (pull.map d) f (g ≫ z.hom) k hk).elim
    fun D h => h.elim fun F h => h.elim fun G h => h.elim fun K H => ?_
  have hD := H.1
  have hF := H.2.1
  have hG := H.2.2.1
  have hK := H.2.2.2
  have hd (y : Y.val.obj (op Z)) : D (α y) = β (d.val.app (op Z) y) := by
    apply hD
    apply regularSpecialization_pointArrow c.U (pull.map d)
    rw [hα' y, hβ', nat]
  have col (j : ℕ) := regularSpecialization_markedComposition (U := c.U) (A := pull.obj Y) (M := M)
    (Y := Y.val.obj (op Z)) (fun y => etaleSectionPullbackPub c.toSource hX
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)) Y Z (TopChart c.U) pt y)
    c.i.conormalObjIsoPullbackKer A aA a α hα' (n := j)
  have hfw := col n e w f a (by with_reducible exact hw') f (𝟙 M) (Category.comp_id _).symm (by
    intro y
    rw [CategoryTheory.Functor.map_id]
    rfl) F hF
  have hgv := col m e' v g a' (by with_reducible exact hv') (g ≫ z.hom) z.hom rfl hz G hG
  let L : Γ(J, ⊤) →ₗ[Γ(c.U, ⊤)] Γ(c.i.conormal.obj, ⊤) :=
    (c.i.conormalObjIsoPullbackKer.inv.val.app (op ⊤)).hom
  have az (y : Γ(c.i.conormal.obj, ⊤)) :
      L (Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.hom ⊤ y) = y :=
    congrArg (fun f => Scheme.Modules.Hom.app f ⊤ y) c.i.conormalObjIsoPullbackKer.hom_inv_id
  have h1 (i) : (L.comp F) (α (e i)) = w i := (congrArg L (hfw i)).trans (az _)
  have h2 (i) : (L.comp G) (α (e' i)) = v i := (congrArg L (hgv i)).trans (az _)
  exact ⟨R, hR, A, B, ha.2.1, ha.2.2.1, hb.2.1, hb.2.2.1, α, β, αh.1, βh.1, D, L.comp F, L.comp G, L.comp K,
    hd, h1, h2, fun y => (map_sub L _ _).symm.trans (congrArg L (hK y))⟩

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_frameDifferenceAt
    {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (P : RelativeDmCotangentPresentation p) (c : RelativeConeEmbeddingChart p)
    [IsAffine c.U] [IsClosedImmersion c.i]
    {N₀ N : StackFiniteLocallyFreeModule X} (δ : N₀.carrier ⟶ N.carrier)
    {Y Y₀ : DifferentialStackModules X} (d : Y ⟶ Y₀)
    (hY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Y)
    (hY₀ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Y₀)
    (ψ : DerivedCategory.Q.obj (double d Stacks.ComplexShape.upIntRelNegOneZero) ⟶ P.cotangentObject hX hS)
    (b : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ Y.dual)
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N₀) ≅ Y₀.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ b.hom =
        b₀.hom ≫ (MonoidalClosed.pre d).app (SheafOfModules.unit (ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor))))
    {n m : ℕ} (w : Fin n → Γ(c.i.conormal.obj, ⊤)) (s : Fin n → N.carrier.val.obj (op c.point))
    (v : Fin m → Γ(c.i.conormal.obj, ⊤)) (t : Fin m → N.carrier.val.obj (op c.point))
    (hw : IsConormalFrame hX hS P d ψ N b c w s)
    (hv : IsConormalFrame hX hS P d ψ N b c v t)
    (x : X.toSchPseudofunctor.CoGrothendieck) (r : x ⟶ c.point) [IsAffine x.base]
    (u : Γ(c.i.conormal.obj, ⊤) →ₛₗ[r.base.appTop.hom] Γ(x.base, ⊤)) :
    let O := (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x)
    ∃ y : N₀.carrier.val.obj (op x), δ.val.app (op x) y =
      (∑ i, (show O from u (w i)) • (show N.carrier.val.obj (op x) from N.carrier.val.map r.op (s i))) -
      (∑ i, (show O from u (v i)) • (show N.carrier.val.obj (op x) from N.carrier.val.map r.op (t i))) := by
  intro O
  have h := (isConormalFrame_iff hX hS P d ψ N b c w s).mp hw
  have h' := (isConormalFrame_iff hX hS P d ψ N b c v t).mp hv
  refine h.elim fun M h => h.elim fun a h => h.elim fun I h => h.elim fun j h =>
    h.elim fun f h => h.elim fun e h => h.elim fun pt h => h.elim fun ι h => h.elim fun π h =>
    h.elim fun q data₁ => ?_
  refine h'.elim fun M' h => h.elim fun a' h => h.elim fun I' h => h.elim fun j' h =>
    h.elim fun g h => h.elim fun e' h => h.elim fun qt h => h.elim fun ι' h => h.elim fun π' h =>
    h.elim fun q' hh => ?_
  have hi := data₁.1
  have hf := data₁.2.1
  have hp := data₁.2.2.1
  have hw' := data₁.2.2.2.1
  have hs := data₁.2.2.2.2.1
  have he := data₁.2.2.2.2.2.1
  have hq := data₁.2.2.2.2.2.2.1
  have hval := data₁.2.2.2.2.2.2.2
  have hi' := hh.1
  have hg := hh.2.1
  have hp' := hh.2.2.1
  have hv' := hh.2.2.2.1
  have ht := hh.2.2.2.2.1
  have he' := hh.2.2.2.2.2.1
  have hq' := hh.2.2.2.2.2.2.1
  have hval' := hh.2.2.2.2.2.2.2
  have eq := regularSpecialization_pairPointUnique hX c pt qt hp hp'
  rw [← eq] at hv'
  have hpt := hp.choose_spec.2.1.trans (congrArg EtaleSiteHom.φ hp.choose_spec.1)
  refine (regularSpecialization_frameHomotopy hX hS P c
    M a I j hi M' a' I' j' hi' d ψ g _ rfl hg f hf).elim fun z h => h.2.elim fun k hk => ?_
  have lin := regularSpecialization_frameLinear (X := X) (S := S) (p := p) hX c (Y := Y) (Y₀ := Y₀) d hY hY₀ pt hpt (M := M) (M' := M') a a' f g
  have lin' := lin z (h.1 ⊤) k hk (n := n) (m := m) e e' w v
  have lin := lin' (by with_reducible exact hw') (by with_reducible exact hv')
  refine lin.elim
    fun R hrs => hrs.2.elim fun A g => g.elim fun B G =>
    G.2.2.2.2.elim fun α q₁ => q₁.elim fun β q₂ =>
    q₂.2.2.elim fun D h => h.elim fun F h => h.elim fun G' h => h.elim fun K hh => ?_
  have hfa := G.1
  have hpa := G.2.1
  have hfb := G.2.2.1
  have hpb := G.2.2.2.1
  have h1 := hh.2.1
  have h2 := hh.2.2.1
  obtain ⟨m₀, ι₀, π₀, hs₀⟩ := affineFrameSplitting hX (normalSheafChartEtaleObject c).object
    (isAffineEtaleObject_schemeChart c.toSource c.etale) Y₀ hY₀
  obtain ⟨l, l₀, hl, basis⟩ := regularSpecialization_dualPair c δ R hrs.1 d b b₀ hb ι π hs ι₀ π₀ hs₀
    α β q₂.1 q₂.2.1 D hh.1
  have : IsAffine c.point.base := inferInstanceAs (IsAffine c.U)
  have H := regularSpecialization_frameContraction δ r l l₀ D hl F G' K hh.2.2.2 u s t
    (fun i => α (e i)) (fun i => α (e' i)) (basis ι π hs e q s he hq hval)
    (basis ι' π' ht e' q' t he' hq' hval')
  simpa only [h1, h2] using H

end HodgeAtoms.Stack
