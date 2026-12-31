module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_source_product_op
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_cocone_iterate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_dual
public section


open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Sheaf MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
open Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Mod[" X "]" => DifferentialStackModules X
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
/-- Derived pullback along a map of Deligne–Mumford stacks. -/
local notation "pull(" f "," hX "," hY ")" => dmStackDerivedPullback f hX hY

attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

local notation "S₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "pt₀" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X
local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

/-- **Source arrow and its ambient equation from the fixed triangle.**
The arrow of the source comparison over the actual product, together with
the ambient equation at the centre, where the absolute triangle of the
glued family, its operator and its comparison map are not given: they are
built from a distinguished triangle on the fixed parts, whose first vertex
is isomorphic to the fixed obstruction complex, and a map from that vertex
completing the comparison on the fixed parts. -/
theorem Stack.bigJFixed_based_source_fixed
    {P B D : StackOver S₀} (hP : IsSeparatedDMFiniteType P) (hB : IsSeparatedDMFiniteType B)
    {t : ℤ} (hD : SmoothAlgebraicStackOfDimension D t)
    (k : StackOver.Hom P D) (g : StackInGroupoids.Hom B.X P.X)
    (hpt : SmoothAlgebraicStackOfDimension pt₀ 0)
    {Z₀ : StackOver S₀} (hZ₀ : IsSeparatedDMFiniteType Z₀)
    (p₀ : StackOver.Hom Z₀ pt₀) (f₀ : StackOver.Hom B Z₀)
    (F₀ : RelativePerfectObstructionTheory (X := Z₀.X) (Y := schemeStack S₀) p₀.left hZ₀.1 hpt.1)
    (m₁ m₀ : ℕ) (q : StackOver.Hom B D) (P₀ : RelativeDmCotangentPresentation q.left)
    (M' : D[P.X]) {Y₀ U : D[B.X]} (Pf : Retract Y₀ U)
    (hq : q.left = g.vcomp k.left)
    (p : StackOver.Hom B pt₀) (hf : p.left = q.left.vcomp D.toBase)
    (F : RelativePerfectObstructionTheory (X := B.X) (Y := schemeStack S₀) p.left hB.1 hpt.1)
    (HE : BehrendFantechiConeWitness hB hpt p F m₁ m₀)
    (Tr : StackCotangentTransitivityForComposite (X := B.X) (B := D.X) (S := schemeStack S₀)
      q.left D.toBase hB.1 hD.1 hpt.1 P₀ (hf ▸ F.presentation))
    (e₀ : (f₀.left ≫ p₀.left : B.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
      p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀)))
    (comp : F₀.IsBaseChangeCompatible F f₀.left (𝟙 (schemeStack S₀)) e₀)
    -- the chain on the source
    (hS : IsAlgebraicStack (schemeStack S₀)) (H : RelativeDmCotangentPresentation B.toBase)
    {n : ℕ} {I : Type*} {G Pt : D[B.X]} (src : Prop)
    (Bi Pi Gi : Fin (n + 1) → D[B.X]) (τ : ∀ i, Gi i ⟶ Pi i) (li : ∀ i, Gi i ⟶ Gi i)
    (ψi : ∀ i, complexDual (Bi i) ⟶ Gi i) (pi : ∀ i, H.cotangentObject hB.1 hS ⟶ Gi i)
    (mi : ∀ i, Pi i ⟶ (shiftFunctor D[B.X] (1 : ℤ)).obj (H.cotangentObject hB.1 hS))
    (pG : H.cotangentObject hB.1 hS ⟶ G) (tG : G ⟶ Pt) (l : G ⟶ G) (ψ : complexDual U ⟶ G)
    (sI : I → ∀ X : D[B.X], X ⟶ X) (Lc : Fin n → I → D[B.X]) (res : ∀ i, U ⟶ Bi i)
    (chain : bigJFixed_based_chain src Bi Pi Gi τ li ψi pi mi pG tG l ψ sI Lc res) (hsrc : src)
    -- the trivial character
    (ι₀ : I) (hs : ∀ {X Y : D[B.X]} (f : X ⟶ Y), sI ι₀ X ≫ f = f ≫ sI ι₀ Y)
    (hone : ∀ X : D[B.X], sI ι₀ X = 𝟙 X)
    -- the triangle of the partial total object
    {mG : Pt ⟶ (H.cotangentObject hB.1 hS)⟦(1 : ℤ)⟧} (hm : Triangle.mk pG tG mG ∈ distTriang _)
    -- the product: the base of the centre, the base of the arms, the cells
    (pr : dmFiniteTypeProperStacks.IsProperStack B)
    {a b : ℤ} {Ac Ab : StackOver S₀}
    (hAc : SmoothAlgebraicStackOfDimension Ac a) (hAb : SmoothAlgebraicStackOfDimension Ab b)
    (dim : t = b + a)
    (uc : StackOver.Hom D Ac) (vc : StackOver.Hom D Ab)
    (cart : IsTwoCartesian vc.left uc.left Ab.toBase Ac.toBase)
    (pA : St B.X ⟶ St Ac.X) (qA : St B.X ⟶ St Ab.X)
    (ec : 𝟙 _ ≫ pA ≅ (q.left : St B.X ⟶ St D.X) ≫ uc.left) (fc : 𝟙 _ ≫ qA ≅ (q.left : St B.X ⟶ St D.X) ≫ vc.left)
    (Pc : RelativeDmCotangentPresentation pA)
    (Fc : RelativeDmCotangentPresentation (pA ≫ Ac.toBase))
    (Jc : RelativeDmCotangentPresentation ((q.left : St B.X ⟶ St D.X) ≫ D.toBase))
    (Tc : StackCotangentTransitivityForComposite pA Ac.toBase hB.1 hAc.1 hS Pc Fc)
    (Vc : StackCotangentTransitivityForComposite (q.left : St B.X ⟶ St D.X) D.toBase hB.1 hD.1 hS P₀ Jc)
    (hFc : Fc.base = schemeStackSmoothAtlas _) (hJc : Jc.base = schemeStackSmoothAtlas _)
    (o : (𝟙 _ ≫ B.toBase : St B.X ⟶ St (schemeStack S₀)) ≅ pA ≫ Ac.toBase) 
    (w : (𝟙 _ ≫ B.toBase : St B.X ⟶ St (schemeStack S₀)) ≅ ((q.left : St B.X ⟶ St D.X) ≫ D.toBase : St B.X ⟶ St (schemeStack S₀)))
    (dw : (𝟙 _ ≫ ((q.left : St B.X ⟶ St D.X) ≫ D.toBase) : St B.X ⟶ St (schemeStack S₀)) ≅ (B.toBase ≫ 𝟙 _ : St B.X ⟶ St (schemeStack S₀)))
    (ic : Gi 0 ≅ Pc.cotangentObject hB.1 hAc.1)
    (hpc : pi 0 ≫ ic.hom = bigJFixed_loop_map (X := B.X) (C := schemeStack S₀) (D := Ac.X)
      (p := B.toBase) (q := pA) hB.1 hS hAc.1 Ac.toBase o H Pc)
    (arm : bigJFixed_based_domain (Q := B) (B := Ab) hB.1 hS H hAb.1 qA
      (biproduct.desc fun j : Fin n => mi j.succ))
    -- the weights of the comb
    {ι : Type*} (r : ι → D[B.X] → ℤ) (laws : ∀ x, bigJFixed_amplitude_rank hB.1 (r x))
    (detect : ∀ A : DifferentialStackModules B.X, Vec[B.X] A →
      (∀ x, r x ((shiftFunctor D[B.X] (1 : ℤ)).obj
        ((DerivedCategory.singleFunctor (DifferentialStackModules B.X) 0).obj A)) = 0) → IsZero A)
    (tri : ∀ i, Triangle.mk (pi i) (τ i) (mi i) ∈ distTriang D[B.X])
    (u : Pt ⟶ Pt) (hu : tG ≫ u = l ≫ tG)
    (vi : ∀ i, Pi i ⟶ Pi i) (hvi : ∀ i, τ i ≫ vi i = li i ≫ τ i)
    (hvm : ∀ i, vi i ≫ mi i = mi i)
    (hH : ∀ i, Epi ((homologyFunctor (DifferentialStackModules B.X) 0).map (τ i)))
    (hPt : PerfectAmplitudeComplex B.X hB.1 Pt) (hY : PerfectAmplitudeComplex B.X hB.1 (⨁ Pi))
    (hl : ∀ A ∈ (List.ofFn fun j => Lc j ι₀).reverse, ∃ M : DifferentialStackModules B.X,
      Vec[B.X] M ∧ Nonempty ((singleFunctor _ (-1)).obj M ≅ A))
    (hL : ∀ A ∈ (List.ofFn fun j => Lc j ι₀).reverse, IsZero A)
    (kc : ℕ) {X : D[B.X]} (Pt' : Retract X Pt) (Yi : Fin (n + 1) → D[B.X])
    (Ti : ∀ i, Retract (Yi i) (Pi i))
    (T : Retract (⨁ Yi) (⨁ Pi)) (hTr : T.r = biproduct.map fun i => (Ti i).r)
    (hp : bigJFixed_spectral_retract ((fun v : Pt ⟶ Pt => v ≫ v)^[kc] (u - sI ι₀ Pt)) Pt')
    (ht : bigJFixed_spectral_retract
      ((fun v : ⨁ Pi ⟶ ⨁ Pi => v ≫ v)^[kc] (biproduct.map vi - sI ι₀ (⨁ Pi))) T)
    (hr : ∀ x, r x X = (((List.ofFn fun j => Lc j ι₀).reverse).map (r x)).sum + r x (⨁ Yi))
    (hT₀ : (Ti 0).r ≫ (Ti 0).i = 𝟙 (Pi 0))
    -- the raw operator on the sections; the loop and the operator fix the triangle
    (xU : U ⟶ U) (hψl : complexDualMap xU ≫ ψ = ψ ≫ l) (hpl : pG ≫ l = pG) (hum : u ≫ mG = mG)
    (hPf : bigJFixed_spectral_retract (xU - sI ι₀ U) Pf)
    (j : (⨁ Yi) ⊞ (pull(g,hP.1,hB.1)).obj M' ≅ ⨁ Pi)
    (hjl : biprod.inl ≫ j.hom = biproduct.map fun i => (Ti i).i)
    -- the fixed triangle and the fixed absolute comparison map
    {Af : D[B.X]} (eA : Af ≅ DerivedCategory.Q.obj F.resolution)
    {α : Af ⟶ complexDual Y₀} {δf : X ⟶ Af⟦(1 : ℤ)⟧}
    (fix : Triangle.mk α (complexDualMap Pf.r ≫ (ψ ≫ tG) ≫ Pt'.r) δf ∈ distTriang _)
    (φf : Af ⟶ H.cotangentObject hB.1 hS) (hφ₁ : α ≫ complexDualMap Pf.r ≫ ψ = φf ≫ pG)
    (hφ₂ : δf ≫ φf⟦(1 : ℤ)⟧' = Pt'.i ≫ mG)
    (h₀ : IsIso ((homologyFunctor _ 0).map φf))
    (h₁ : Epi ((homologyFunctor _ (-1)).map φf))
    (hz : IsZero ((homologyFunctor _ 1).obj (DerivedCategory.Q.obj F.resolution))) :
    ∃ Ψ : complexDual U ⟶ P₀.cotangentObject hB.1 hD.1,
      BigJAssembly.SourceNormalization hP hB hD k g hpt hZ₀ p₀ f₀ F₀ m₁ m₀ q P₀ M' Pf Ψ ∧
      ∀ {V W Zt : D[B.X]} (x : U ⟶ V) (π : W ⟶ complexDual Zt) (β : Bi 0 ⟶ Zt)
        (rhs : W ⟶ P₀.cotangentObject hB.1 hD.1),
        π ≫ complexDualMap β ≫ ψi 0 ≫ ic.hom ≫
          bigJFixed_loop_map (X := B.X) (C := Ac.X) (D := D.X)
            (p := pA) (q := q.left) hB.1 hAc.1 hD.1 uc.left ec Pc P₀ = rhs →
        π ≫ complexDualMap (biprod.lift x (res 0) ≫ biprod.snd ≫ β) ≫ Ψ = rhs := by
  obtain ⟨R, hRi, -, hR⟩ := bigJFixed_spectral_dual xU (sI ι₀ U) Pf hPf
  have ha : (complexDualMap xU - complexDualMap (sI ι₀ U)) ≫ ψ = ψ ≫ (l - sI ι₀ G) := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, hψl, hone, hone, complexDualMap_id,
      Category.id_comp, Category.comp_id]
  have hu' : tG ≫ (u - sI ι₀ Pt) = (l - sI ι₀ G) ≫ tG := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, hu, hone, hone, Category.id_comp,
      Category.comp_id]
  have hpl' : pG ≫ (l - sI ι₀ G) = 0 := by
    rw [Preadditive.comp_sub, hpl, hone, Category.comp_id, sub_self]
  have hum' : (u - sI ι₀ Pt) ≫ mG = 0 := by
    rw [Preadditive.sub_comp, hum, hone, Category.id_comp, sub_self]
  obtain ⟨Ua, aa, ca, RA, ua, abs, hua, hsa, hA, hap, hcm⟩ :=
    bigJFixed_spectral_cocone_iterate hm _ _ _ ha hu' hpl' hum' R hR n kc Pt' hp hRi fix φf
      hφ₁ hφ₂
  obtain ⟨Pa, hPai, hPar, hPa⟩ := bigJFixed_spectral_retract_iso hA eA
  have hxU : complexDualMap xU ≫ ψ ≫ tG = (ψ ≫ tG) ≫ u := by
    rw [← Category.assoc, hψl, Category.assoc, Category.assoc, hu]
  have hφ : Pa.r ≫ Pa.i ≫ RA.r ≫ φf = RA.r ≫ φf := by
    rw [hPai, hPar]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, RA.retract_assoc]
  have hPφ : Pa.i ≫ RA.r ≫ φf = eA.inv ≫ φf := by
    rw [hPai, Category.assoc, RA.retract_assoc]
  have h₀' : IsIso ((homologyFunctor _ 0).map (Pa.i ≫ RA.r ≫ φf)) := by
    rw [hPφ, CategoryTheory.Functor.map_comp]
    infer_instance
  have h₁' : Epi ((homologyFunctor _ (-1)).map (Pa.i ≫ RA.r ≫ φf)) := by
    rw [hPφ, CategoryTheory.Functor.map_comp]
    exact epi_comp' (IsIso.epi_of_iso _) h₁
  obtain ⟨C, hsrcC, -, hC⟩ := Stack.bigJFixed_based_source_product_op hP hB hD k g hpt hZ₀ p₀ f₀ F₀
    m₁ m₀ q P₀ M' Pf hq p hf F HE Tr e₀ comp hS H src Bi Pi Gi τ li ψi pi mi pG tG l ψ sI Lc res
    chain hsrc ι₀ @hs hone hm pr hAc hAb dim uc vc cart pA qA ec fc Pc Fc Jc Tc Vc hFc hJc o w dw
    ic hpc arm r laws detect tri u hu vi hvi hvm hH hPt hY hl hL kc Pt' Yi Ti T hTr hp ht hr hT₀
    abs xU hxU Pa ua hua hsa hPa hPf j hjl (RA.r ≫ φf) hφ hap hcm h₀' h₁' hz
  refine ⟨ψ ≫ C, hsrcC, fun x π β rhs h => ?_⟩
  rw [biprod.lift_snd_assoc, complexDualMap_comp, ← h]
  simp only [Category.assoc] at hC ⊢
  rw [hC]

end HodgeAtoms
