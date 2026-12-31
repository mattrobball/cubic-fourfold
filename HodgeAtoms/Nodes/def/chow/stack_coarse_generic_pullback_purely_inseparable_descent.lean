module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
import HodgeAtoms.Nodes.«def».chow.coarse_generic_pullback_invariant
import HodgeAtoms.Nodes.«def».chow.coarse_generic_pullback_restricted_cover
import HodgeAtoms.Nodes.«def».chow.coarse_generic_pullback_test_factorization
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.restricted_invariant_descent
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.ResidueField
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Affine
import StacksFrontier.AlgebraicGeometry.Descent.FpqcLocalAtTarget
import TauCeti.AlgebraicGeometry.Scheme.StrictLocalRing

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- An element of the residue field at a point over the generic point of the selected
coarse open whose power by a power of the exponential characteristic of the generic
residue field lies in that field already lies in it. Spread the element and its power
to a neighbourhood of the point; on the reduced étale overlaps the two sections have
equal powers, hence agree by Frobenius injectivity, and the resulting rational section
on the stack descends over the dense open image to the coarse open, where
`coarsePair_allRegularGerms` represents it by an element of the generic residue field
with the same evaluation at the point. -/
@[blueprint "stack_coarse_generic_pullback_purely_inseparable_descent"]
theorem coarseGenericPullbackPurelyInseparableDescent_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) t) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let α : yoneda.obj U ⟶ c.1.left.obj :=
      homOfStrongTrans (t.vcomp c.2.1.left)
    ∀ (Q : Scheme.{u}) (aQ : Q ⟶ U) (ψ : Q ⟶ V),
      IsPullback (yoneda.map ψ) (yoneda.map aQ) c.2.2.2.1 α →
      ∀ (q : Q) (hqψ : ψ q = genericPoint V),
        letI : Algebra ↥(V.residueField (genericPoint V)) ↥(Q.residueField q) :=
          ((ψ.residueFieldMap q).hom.comp (V.residueFieldCongr hqψ).inv.hom).toAlgebra
        ∀ l : ↥(Q.residueField q),
          (∃ n : ℕ, l ^ (ringExpChar ↥(V.residueField (genericPoint V)) ^ n) ∈
            (algebraMap ↥(V.residueField (genericPoint V)) ↥(Q.residueField q)).range) →
          l ∈ (algebraMap ↥(V.residueField (genericPoint V))
            ↥(Q.residueField q)).range := by
  classical
  dsimp only
  intro Q aQ ψ hpb q hqψ l hl
  obtain ⟨n, k0, hk0⟩ := hl
  have hlk := hk0.symm
  obtain ⟨D, hqD, _VVsp, _hηsp, f, _gsp, _hψDQ, hfeval, _hgeval, _hfpow, hinv⟩ :=
    coarseGenericPullback_invariant_of_generic X W U t hEtale Q aQ ψ hpb q hqψ l k0 n hlk
  obtain ⟨VV, hηVV, hEt, hSurj⟩ :=
    coarseGenericPullback_restrictedCover_of_generic X W U t hEtale Q aQ ψ hpb q hqψ D hqD
  let c := selectedCoarseDenseAffineOpen X W
  let π := c.2.1.left
  let eVV : StackInGroupoids.Hom (schemeStack VV.toScheme) (ofAlgSpace c.1.left) :=
    (schemeStackMap VV.ι).vcomp (ofPresheafHom c.2.2.2.1)
  let Ystack : StackInGroupoids.{u} := twoFibreProductStack π eVV
  let gY : StackInGroupoids.Hom Ystack W.W.toStack :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π eVV
  let dmap : D.toScheme ⟶ U := D.ι ≫ aQ
  let pW : StackInGroupoids.Hom (schemeStack D.toScheme) W.W.toStack :=
    (schemeStackMap dmap).vcomp t
  have hEt' : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} gY pW) := hEt
  have hSurj' : IsRepresentableWith (HoldsViaSome @Surjective)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} gY pW) := hSurj
  let S0 : Scheme.{u} := ⊤_ Scheme.{u}
  let ι1 : ULift.{u} (Fin 1) := ⟨0⟩
  let A1 : Scheme.{u} := AlgebraicGeometry.AffineSpace (ULift.{u} (Fin 1)) S0
  let Aalg : AlgSpace.{u} := AlgSpace.ofScheme.obj A1
  let fD : Γ(D.toScheme, ⊤) := D.ι.appLE D ⊤ D.ι_preimage_self.ge f
  let mmD : D.toScheme ⟶ A1 :=
    ((AlgebraicGeometry.AffineSpace.homOverEquiv S0).symm (fun _ => fD)).1
  let uHom : StackInGroupoids.Hom (schemeStack D.toScheme) (ofAlgSpace Aalg) :=
    ofPresheafHom (yoneda.map mmD)
  have hmmDcoord : ∀ i : ULift.{u} (Fin 1),
      mmD.appTop (AlgebraicGeometry.AffineSpace.coord S0 i) = fD := by
    intro i
    have h1 : mmD = AlgebraicGeometry.AffineSpace.homOfVector (D.toScheme ↘ S0)
        (fun _ => fD) :=
      AlgebraicGeometry.AffineSpace.homOverEquiv_symm_apply_coe S0 _
    rw [h1]
    exact AlgebraicGeometry.AffineSpace.homOfVector_appTop_coord _ _ i
  have huPt : ∀ (T : Scheme.{u}) (c : T ⟶ D.toScheme),
      pt Aalg.obj ((uHom.app ⟨op T⟩).toFunctor.obj
        (⟨⟨c⟩⟩ : (schemeStack D.toScheme).toSchPseudofunctor.obj ⟨op T⟩)) = c ≫ mmD := by
    intro T c
    show Pseudofunctor.ofPresheaf.objEquiv (P := Aalg.obj) (op T)
      ((uHom.app ⟨op T⟩).toFunctor.obj
        (⟨⟨c⟩⟩ : (schemeStack D.toScheme).toSchPseudofunctor.obj ⟨op T⟩)) = c ≫ mmD
    exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _
  have hinvR : ∀ (T : Scheme.{u}) (a b : T ⟶ D.toScheme),
      Nonempty ((pW.app ⟨op T⟩).toFunctor.obj
          (⟨⟨a⟩⟩ : (schemeStack D.toScheme).toSchPseudofunctor.obj ⟨op T⟩) ≅
        (pW.app ⟨op T⟩).toFunctor.obj
          (⟨⟨b⟩⟩ : (schemeStack D.toScheme).toSchPseudofunctor.obj ⟨op T⟩)) →
      pt Aalg.obj ((uHom.app ⟨op T⟩).toFunctor.obj
          (⟨⟨a⟩⟩ : (schemeStack D.toScheme).toSchPseudofunctor.obj ⟨op T⟩)) =
        pt Aalg.obj ((uHom.app ⟨op T⟩).toFunctor.obj
          (⟨⟨b⟩⟩ : (schemeStack D.toScheme).toSchPseudofunctor.obj ⟨op T⟩)) := by
    intro T a b ⟨isoW⟩
    rw [huPt T a, huPt T b]
    let EA := StackInGroupoids.yonedaEquiv T W.W.toStack
    have hEq : ∀ c : T ⟶ D.toScheme,
        EA.functor.obj ((schemeStackMap (c ≫ D.ι ≫ aQ)).vcomp t) =
          (pW.app ⟨op T⟩).toFunctor.obj
            (⟨⟨c⟩⟩ : (schemeStack D.toScheme).toSchPseudofunctor.obj ⟨op T⟩) := by
      intro c
      have stepL : EA.functor.obj ((schemeStackMap (c ≫ D.ι ≫ aQ)).vcomp t) =
          (t.app ⟨op T⟩).toFunctor.obj (⟨⟨𝟙 T ≫ (c ≫ D.ι ≫ aQ)⟩⟩ :
            (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩) := by
        show ((t.app ⟨op T⟩).toFunctor.obj
          (((schemeStackMap (c ≫ D.ι ≫ aQ)).app ⟨op T⟩).toFunctor.obj (⟨⟨𝟙 T⟩⟩ :
            (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩))) = _
        congr 1
      have stepR : (pW.app ⟨op T⟩).toFunctor.obj
            (⟨⟨c⟩⟩ : (schemeStack D.toScheme).toSchPseudofunctor.obj ⟨op T⟩) =
          (t.app ⟨op T⟩).toFunctor.obj (⟨⟨c ≫ dmap⟩⟩ :
            (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩) := by
        show ((t.app ⟨op T⟩).toFunctor.obj
          (((schemeStackMap dmap).app ⟨op T⟩).toFunctor.obj (⟨⟨c⟩⟩ :
            (schemeStack D.toScheme).toSchPseudofunctor.obj ⟨op T⟩))) = _
        congr 1
      rw [stepL, stepR]
      have hmorph : (𝟙 T ≫ (c ≫ D.ι ≫ aQ)) = c ≫ dmap := by
        show (𝟙 T ≫ (c ≫ D.ι ≫ aQ)) = c ≫ (D.ι ≫ aQ)
        rw [Category.id_comp]
      exact congrArg (fun m : T ⟶ U => (t.app ⟨op T⟩).toFunctor.obj
        (⟨⟨m⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩)) hmorph
    let eIso : EA.functor.obj ((schemeStackMap (a ≫ D.ι ≫ aQ)).vcomp t) ≅
        EA.functor.obj ((schemeStackMap (b ≫ D.ι ≫ aQ)).vcomp t) :=
      eqToIso (hEq a) ≪≫ isoW ≪≫ (eqToIso (hEq b)).symm
    have hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((schemeStackMap (a ≫ D.ι ≫ aQ)).vcomp t)
        ((schemeStackMap (b ≫ D.ι ≫ aQ)).vcomp t)) :=
      ⟨((asIso (EA.unitIso.hom.app _)) ≪≫ EA.inverse.mapIso eIso ≪≫
        (asIso (EA.unitIso.inv.app _))).hom.as⟩
    have hfab : a.appTop fD = b.appTop fD := hinv T a b hmod
    have happTop_comp : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (s : Γ(Z, ⊤)),
        (f ≫ g).appTop s = f.appTop (g.appTop s) := by
      intro X Y Z f g s
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop]
      rfl
    apply AlgebraicGeometry.AffineSpace.hom_ext
    · exact CategoryTheory.Limits.terminal.hom_ext _ _
    · intro i
      rw [happTop_comp, happTop_comp, hmmDcoord i]
      exact hfab
  obtain ⟨kHom, hkHom⟩ := restrictedInvariantDescent gY D.toScheme pW hEt' hSurj' Aalg uHom hinvR
  obtain ⟨φ, htest⟩ := coarseGenericPullback_testFactorization_of_generic X W U t
    Q aQ ψ hpb D VV Aalg uHom kHom hkHom
  -- Step 4: test the factorization at `Spec κ(q)`.
  let ρcat := ψ.residueFieldMap q
  have haSpecMem : (Q.fromSpecResidueField q) default ∈ D := by
    rw [AlgebraicGeometry.Scheme.fromSpecResidueField_apply]
    exact hqD
  let aSpec : Spec (Q.residueField q) ⟶ D.toScheme :=
    (D.liftSpecOfMem haSpecMem).left
  have haSpecι : aSpec ≫ D.ι = Q.fromSpecResidueField q :=
    AlgebraicGeometry.Scheme.Opens.liftSpecOfMem_left_ι D haSpecMem
  have hb0Mem : ((selectedCoarseDenseAffineOpen X W).2.2.1.fromSpecResidueField
      (ψ q)) default ∈ VV := by
    rw [AlgebraicGeometry.Scheme.fromSpecResidueField_apply, hqψ]
    exact hηVV
  let b0 : Spec ((selectedCoarseDenseAffineOpen X W).2.2.1.residueField (ψ q)) ⟶
      VV.toScheme :=
    (VV.liftSpecOfMem hb0Mem).left
  have hb0ι : b0 ≫ VV.ι =
      (selectedCoarseDenseAffineOpen X W).2.2.1.fromSpecResidueField (ψ q) :=
    AlgebraicGeometry.Scheme.Opens.liftSpecOfMem_left_ι VV hb0Mem
  let bSpec : Spec (Q.residueField q) ⟶ VV.toScheme := Spec.map ρcat ≫ b0
  have hψSpec : Spec.map ρcat ≫
        (selectedCoarseDenseAffineOpen X W).2.2.1.fromSpecResidueField (ψ q) =
      Q.fromSpecResidueField q ≫ ψ :=
    AlgebraicGeometry.Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField ψ q
  have hcompat : aSpec ≫ D.ι ≫ ψ = bSpec ≫ VV.ι := by
    calc aSpec ≫ D.ι ≫ ψ = (aSpec ≫ D.ι) ≫ ψ := (Category.assoc aSpec D.ι ψ).symm
      _ = Q.fromSpecResidueField q ≫ ψ := by rw [haSpecι]
      _ = Spec.map ρcat ≫
            (selectedCoarseDenseAffineOpen X W).2.2.1.fromSpecResidueField (ψ q) :=
        hψSpec.symm
      _ = Spec.map ρcat ≫ (b0 ≫ VV.ι) := by rw [hb0ι]
      _ = bSpec ≫ VV.ι := (Category.assoc (Spec.map ρcat) b0 VV.ι).symm
  let z : Spec ((selectedCoarseDenseAffineOpen X W).2.2.1.residueField (ψ q)) ⟶ A1 :=
    φ.hom.app (op (Spec ((selectedCoarseDenseAffineOpen X W).2.2.1.residueField (ψ q)))) b0
  have htest' : aSpec ≫ mmD = φ.hom.app (op (Spec (Q.residueField q))) bSpec := by
    have h := htest (Spec (Q.residueField q)) aSpec bSpec hcompat
    rw [huPt (Spec (Q.residueField q)) aSpec] at h
    exact h
  have hnat : φ.hom.app (op (Spec (Q.residueField q))) bSpec = Spec.map ρcat ≫ z := by
    have h := CategoryTheory.ConcreteCategory.congr_hom
      (φ.hom.naturality (Spec.map ρcat).op) b0
    exact h
  have ham : aSpec ≫ mmD = Spec.map ρcat ≫ z := htest'.trans hnat
  -- Step 5: evaluate both sides at the coordinate, then apply `ΓSpecIso`.
  have happTop_comp : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (s : Γ(Z, ⊤)),
      (f ≫ g).appTop s = f.appTop (g.appTop s) := by
    intro X Y Z f g s
    rw [AlgebraicGeometry.Scheme.Hom.comp_appTop]
    rfl
  have hLeft : (AlgebraicGeometry.Scheme.ΓSpecIso (Q.residueField q)).hom
      (aSpec.appTop fD) = l := by
    have hle : (⊤ : (Spec (Q.residueField q)).Opens) ≤
        (Q.fromSpecResidueField q) ⁻¹ᵁ D := by
      intro x _
      show (Q.fromSpecResidueField q) x ∈ D
      rw [AlgebraicGeometry.Scheme.fromSpecResidueField_apply]
      exact hqD
    have h1 : aSpec.appTop fD =
        (Q.fromSpecResidueField q).appLE D ⊤ hle f := by
      have e2 : (⊤ : (Spec (Q.residueField q)).Opens) ≤
          aSpec ⁻¹ᵁ (⊤ : D.toScheme.Opens) := fun x _ => trivial
      have hcomp := CategoryTheory.ConcreteCategory.congr_hom
        (AlgebraicGeometry.Scheme.Hom.appLE_comp_appLE aSpec D.ι D ⊤ ⊤
          D.ι_preimage_self.ge e2) f
      rw [Stacks.Descent.appLE_top_top aSpec e2] at hcomp
      simp only [haSpecι] at hcomp
      exact hcomp
    rw [h1]
    have h2 := CategoryTheory.ConcreteCategory.congr_hom
      (Stacks.AlgebraicGeometry.fromSpecResidueField_appLE_eval Q D q hqD hle) f
    exact h2.trans hfeval
  let w : ↥((selectedCoarseDenseAffineOpen X W).2.2.1.residueField (ψ q)) :=
    (AlgebraicGeometry.Scheme.ΓSpecIso
      ((selectedCoarseDenseAffineOpen X W).2.2.1.residueField (ψ q))).hom
      (z.appTop (AlgebraicGeometry.AffineSpace.coord S0 ι1))
  have hRight : (AlgebraicGeometry.Scheme.ΓSpecIso (Q.residueField q)).hom
      ((Spec.map ρcat ≫ z).appTop
        (AlgebraicGeometry.AffineSpace.coord S0 ι1)) = ρcat.hom w := by
    rw [happTop_comp]
    have hnat := CategoryTheory.ConcreteCategory.congr_hom
      (AlgebraicGeometry.Scheme.ΓSpecIso_naturality ρcat)
      (z.appTop (AlgebraicGeometry.AffineSpace.coord S0 ι1))
    exact hnat
  have hρw : ρcat.hom w = l := by
    have hcoord := congrArg (fun m : Spec (Q.residueField q) ⟶ A1 =>
      (AlgebraicGeometry.Scheme.ΓSpecIso (Q.residueField q)).hom
        (m.appTop (AlgebraicGeometry.AffineSpace.coord S0 ι1))) ham
    rw [hRight] at hcoord
    have hleftcoord : (AlgebraicGeometry.Scheme.ΓSpecIso (Q.residueField q)).hom
        ((aSpec ≫ mmD).appTop (AlgebraicGeometry.AffineSpace.coord S0 ι1)) = l := by
      rw [happTop_comp, hmmDcoord ι1]
      exact hLeft
    rw [hleftcoord] at hcoord
    exact hcoord.symm
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties X W).2.2
  refine ⟨((selectedCoarseDenseAffineOpen X W).2.2.1.residueFieldCongr hqψ).hom w, ?_⟩
  letI : Algebra
      ↥((selectedCoarseDenseAffineOpen X W).2.2.1.residueField
        (genericPoint (selectedCoarseDenseAffineOpen X W).2.2.1))
      ↥(Q.residueField q) :=
    ((ψ.residueFieldMap q).hom.comp
      ((selectedCoarseDenseAffineOpen X W).2.2.1.residueFieldCongr hqψ).inv.hom).toAlgebra
  have halg : algebraMap
        ↥((selectedCoarseDenseAffineOpen X W).2.2.1.residueField
          (genericPoint (selectedCoarseDenseAffineOpen X W).2.2.1))
        ↥(Q.residueField q)
        (((selectedCoarseDenseAffineOpen X W).2.2.1.residueFieldCongr hqψ).hom w) =
      ρcat.hom w := by
    show ((ψ.residueFieldMap q).hom.comp
        ((selectedCoarseDenseAffineOpen X W).2.2.1.residueFieldCongr hqψ).inv.hom)
        (((selectedCoarseDenseAffineOpen X W).2.2.1.residueFieldCongr hqψ).hom w) =
      ρcat.hom w
    rw [RingHom.comp_apply]
    congr 1
    exact Iso.hom_inv_id_apply _ _
  exact halg.trans hρw

end HodgeAtoms.Stack
