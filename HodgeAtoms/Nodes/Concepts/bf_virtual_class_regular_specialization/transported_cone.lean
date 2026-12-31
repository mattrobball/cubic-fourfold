module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pullback_witness
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_gysin
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.fiberwise_equiv_flat_zero

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- Transport the marked cone of the compatible theory to the two-fibre product.
This identifies the precise fundamental class to compare with refined Gysin. -/
theorem regularSpecialization_exists_transportedCone
    {K : Type} [Field K]
    {X B T' T : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ c : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hT' : IsSeparatedDMFiniteType T')
    (hT : IsSeparatedDMFiniteType T) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (t : StackOver.Hom B T) (i : StackOver.Hom T' T)
    (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (hB' : SmoothAlgebraicStackOfDimension (StackOver.twoFibreProduct t i) (b - (c : ℤ)))
    (p' : StackOver.Hom
      (StackOver.twoFibreProduct (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t)
        i)
      (StackOver.twoFibreProduct t i))
    (e : ((StackOver.twoFibreProductFst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i).left ≫
        p.left : (StackOver.twoFibreProduct (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i).X.toSchPseudofunctor ⟶
        B.X.toSchPseudofunctor) ≅
      p'.left ≫ (StackOver.twoFibreProductFst t i).left)
    (cartesian : IsObstructionBaseChangeSquare p p'
      (StackOver.twoFibreProductFst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i)
      (StackOver.twoFibreProductFst t i) e)
    (E' : RelativePerfectObstructionTheory p'.left
      (twoFibreProduct_dmFiniteType hT' hT hX i
        (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t)).1 hB'.1)
    (compatible : E.IsBaseChangeCompatible E'
      (StackOver.twoFibreProductFst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i).left
      (StackOver.twoFibreProductFst t i).left e)
    (hE' : BehrendFantechiConeWitness (E := E')
      (twoFibreProduct_dmFiniteType hT' hT hX i
        (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t)) hB' p' r₁ r₀) :
    let test : StackOver.Hom X T := @CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t
    let X' := StackOver.twoFibreProduct test i
    let B' := StackOver.twoFibreProduct t i
    let g : StackOver.Hom X' X := StackOver.twoFibreProductFst test i
    let j : StackOver.Hom B' B := StackOver.twoFibreProductFst t i
    let hX' : IsSeparatedDMFiniteType X' := twoFibreProduct_dmFiniteType hT' hT hX i test
    let M₁' := stackFiniteLocallyFree_pullback g.left hE.M₁
    let M₀' := stackFiniteLocallyFree_pullback g.left hE.M₀
    let S : Scheme.{0} := Spec (CommRingCat.of K)
    let V : StackOver S := ⟨hE.V₁.total, hE.V₁.proj.vcomp X.toBase⟩
    let hV := (hE.bundle_geometry hX hB p E).1
    let π : StackOver.Hom V X := Over.homMk hE.V₁.proj rfl
    let testV : StackOver.Hom V T := @CategoryStruct.comp _ _ V.toOver X.toOver T.toOver π test
    let P := StackOver.twoFibreProduct testV i
    let hP := twoFibreProduct_dmFiniteType hT' hT hV i testV
    let CE : ClosedSubstack V.X :=
      cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) hE.bundleEq)
        (hE.presentation.cone.subcone.inverseImage hE.presentation.quotient.left)
    let a := b + (r₀ : ℤ) - r₁
    let d := a + (r₁ : ℤ)
    let k := (b - (c : ℤ)) + r₀ - r₁
    ∃ (F : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
      (hF : BehrendFantechiConeWitness (E := F) hX' hB' p' r₁ r₀),
      let W : StackOver S := ⟨hF.V₁.total, hF.V₁.proj.vcomp X'.toBase⟩
      let CF : ClosedSubstack W.X :=
        cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) hF.bundleEq)
          (hF.presentation.cone.subcone.inverseImage hF.presentation.quotient.left)
      E.IsBaseChangeCompatible F g.left j.left e ∧
      hF.M₁ = M₁' ∧ hF.M₀ = M₀' ∧
      HEq hF.δ (stackFiniteLocallyFree_pullbackMap g.left hE.δ) ∧
      ∃ (gV : StackOver.Hom W V) (φ : StackOver.Hom W P) (R : ClosedSubstack P.X),
        IsTwoCartesian gV.left hF.V₁.proj hE.V₁.proj g.left ∧
        φ.left.IsFiberwiseEquiv ∧
        Nonempty (@Iso (W.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory
          (φ.left.vcomp (StackOver.twoFibreProductFst testV i).left) gV.left) ∧
        R.inverseImage φ.left = CF ∧
        (rationalChowReindex (X := X'.X) (show a - c = k by omega)
          (refinedGysin hT' hT hX i test c hi a (behrendFantechiVirtualClass hX hB p E hE)) =
            behrendFantechiVirtualClass hX' hB' p' E' hE' ↔
         refinedGysin hT' hT hV i testV c hi d (closedSubstackFundamentalChowClass V hV CE d) =
           closedSubstackFundamentalChowClass P hP R (d - c)) := by
  classical
  intro test X' B' g j hX' M₁' M₀' S V hV π testV P hP CE a d k
  obtain ⟨U, u, _, sq, F, hF, hA, hfst, hsnd, _, _, hc, hm, hm₀, hδ, hU, hclass⟩ :=
    bf_regularSpecialization_pullbackWitness hX hT' hT hB p t i E hE hB' p' e cartesian
      E' compatible hE'
  refine ⟨F, hF, ?_⟩
  intro W CF
  refine ⟨hc, hm, hm₀, hδ, ?_⟩
  let cart := fun (M : StackFiniteLocallyFreeModule X'.X)
      (A : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX'.1 r₁ M) =>
    ∃ f : StackOver.Hom ⟨A.total, A.proj.vcomp X'.toBase⟩ V,
      IsTwoCartesian f.left A.proj hE.V₁.proj g.left
  have hcart : cart hF.M₁ hF.V₁ := by
    have transport : ∀ (M : StackFiniteLocallyFreeModule X'.X)
        (A : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX'.1 r₁ M),
        hF.M₁ = M → HEq hF.V₁ A → cart M A → cart hF.M₁ hF.V₁ := by
      intro M A h hA'
      cases h
      cases eq_of_heq hA'
      exact id
    exact transport M₁' U hm hU ⟨u, sq, hA, hfst, hsnd⟩
  obtain ⟨gV, hs⟩ := hcart
  obtain ⟨φ_W, hf, hn, he, hφ, hiff⟩ :=
    regularSpecialization_iff_coneGysin hX hT' hT hB p t i hi E hE hB' p' F hF gV hs
  obtain ⟨ψ, _, ⟨cellψφ⟩, ⟨cellφψ⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv φ_W he
  let hW := (hF.bundle_geometry hX' hB' p' F).1
  let ψm : StackInGroupoids.Hom P.X W.X := ψ.left
  let φWm : StackInGroupoids.Hom W.X P.X := φ_W.left
  let CFW₁ : ClosedSubstack P.X := CF.inverseImage ψm
  have hCF_inv : CFW₁.inverseImage φWm = CF := by
    apply le_antisymm
    · rw [ClosedSubstack.le_iff]
      intro T x hx
      have hx1 : CFW₁.objects.prop T ((φWm.app T).toFunctor.obj x) :=
        (ClosedSubstack.mem_inverseImage_iff CFW₁ φWm T x).mp hx
      have hx1' : (CF.inverseImage ψm).objects.prop T
          ((φWm.app T).toFunctor.obj x) := by
        simpa only [CFW₁] using hx1
      have hx2 : CF.objects.prop T
          ((ψm.app T).toFunctor.obj ((φWm.app T).toFunctor.obj x)) :=
        (ClosedSubstack.mem_inverseImage_iff CF ψm T _).mp hx1'
      let e := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellφψ T)
      have := CF.isClosedUnderIsomorphisms
      have := Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms.isClosedUnderIsomorphisms
        (P := CF.objects) T
      exact (CF.objects.prop T).prop_of_iso (e.app x) hx2
    · rw [ClosedSubstack.le_iff]
      intro T x hx
      rw [ClosedSubstack.mem_inverseImage_iff]
      have hx1 : (CF.inverseImage ψm).objects.prop T
          ((φWm.app T).toFunctor.obj x) := by
        rw [ClosedSubstack.mem_inverseImage_iff]
        let e := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellφψ T)
        have := CF.isClosedUnderIsomorphisms
        have := Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms.isClosedUnderIsomorphisms
          (P := CF.objects) T
        exact (CF.objects.prop T).prop_of_iso (e.app x).symm hx
      simpa only [CFW₁] using hx1
  refine ⟨gV, φ_W, CFW₁, hs, he, hφ, hCF_inv, ?_⟩
  rw [hclass]
  refine hiff.trans ?_
  let m := d - (c : ℤ)
  let l := k + (r₁ : ℤ)
  let pull := rationalChowFlatPullback hW hP φ_W hf 0 hn m
  have hdeg : m + (0 : ℤ) = l := by omega
  have hr : rationalChowReindex (X := W.X) hdeg
      (pull (closedSubstackFundamentalChowClass P hP CFW₁ m)) =
        closedSubstackFundamentalChowClass W hW CF l := by
    unfold pull
    rw [rationalChowFlatPullback_closedSubstackFundamentalChowClass hW hP φ_W hf hn CFW₁]
    refine (closedSubstackFundamentalChowClass_reindex (X := W) hW
      (CFW₁.inverseImage φWm) hdeg).trans ?_
    exact congrArg (fun A => closedSubstackFundamentalChowClass W hW A l) hCF_inv
  obtain ⟨_, _, hbij⟩ := flatPullback_bijective_of_mutualTwoIso hW hP φ_W ψ cellφψ cellψφ
  have hinj : Function.Injective pull := (hbij m).1
  have hundo : ∀ z : rationalChowGroup W.X (m + 0),
      rationalChowReindex (X := W.X) hdeg.symm (rationalChowReindex (X := W.X) hdeg z) = z := by
    intro z
    rw [rationalChowReindex_trans_apply]
    exact rationalChowReindex_rfl z
  rw [← hr]
  constructor
  · intro h
    apply hinj
    have h' := congrArg (rationalChowReindex (X := W.X) hdeg.symm) h
    rw [hundo, hundo] at h'
    exact h'
  · intro h
    rw [h]

end HodgeAtoms.Stack
