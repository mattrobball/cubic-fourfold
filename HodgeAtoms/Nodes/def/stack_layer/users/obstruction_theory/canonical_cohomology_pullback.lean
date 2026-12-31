module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.square_category
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.canonical_cohomology_pullback.site_data
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.canonical_cohomology_pullback.ext_unique
import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite

/-!
# The canonical pullback on étale cohomology along a morphism of algebraic spaces

New-layer restatement (over all schemes of a universe `u`, no base) of the old node
`…etale_site_cohomology.canonical_cohomology_pullback` (stated there for algebraic spaces over
`Spec ℂ` at universe 0; nothing in it uses the complex numbers). An algebraic space is TauCeti's
`AlgSpace`, regarded as a stack through `ofAlgSpace`, and a morphism of algebraic spaces is a
morphism of `AlgSpace`.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasExt.standard

/-- For algebraic spaces `X₁` and `X₂` and a morphism `c : X₁ ⟶ X₂`, let
`Jᵢ` be their scheme-object small étale sites and `p₁, p₂` the projections of the square
category of `inverse_image_exact`. The inverse image is the canonical functor
`c⁻¹ = a₁ ∘ Lan_{p₁} ∘ p₂^* ∘ (forget)` (sheafification after left Kan extension), and the
adjunction `c⁻¹ ⊣ c_*` is the canonical one: the composite of Mathlib's `ranAdjunction`
along `p₂`, `lanAdjunction` along `p₁` and `sheafificationAdjunction` on `J₁`, restricted to
sheaves on `J₂` along the full embedding `sheafToPresheaf` and the identification `iStar` of
`c_*` with `Ran_{p₂} ∘ p₁^*`. The functor `c⁻¹` is exact, and its comparison
`κ : c⁻¹ℤ_{J₂} ≅ ℤ_{J₁}` (adjoint to the unit-section map `η : ℤ_{J₂} ⟶ c_*ℤ_{J₁}`) is an
isomorphism. For every `n : ℕ` and abelian sheaf `F` on `J₂` the canonical homomorphism
`c* : Hⁿ(J₂,F) → Hⁿ(J₁,c⁻¹F)` (`Hⁿ(J,F) := Sheaf.H F n = Extⁿ(ℤ_J,F)`) is the map on Ext
induced by the exact functor `c⁻¹` followed by transport along `κ`. The family is natural
in `F`, commutes with the connecting homomorphisms of every short exact sequence, in degree
zero is `x ↦ c⁻¹(x) ∘ κ⁻¹` (Lean: `κ⁻¹ ≫ c⁻¹(x)`), the map `Γ(X₂,F) → Γ(X₁,c⁻¹F)` adjoint under `c⁻¹ ⊣ c_*`, and it
is the unique natural family commuting with all connecting homomorphisms and having that
degree-zero component. -/
@[blueprint "def.stack_layer.users.obstruction_theory.canonical_cohomology_pullback"]
theorem etaleCohomologyPullback (X1 X2 : AlgSpace.{u}) (c : X1 ⟶ X2) :
    let B := inverseImageSquareCategory X1 X2 c
    let Sq := B.1
    let p1 := B.2.1
    let p2 := B.2.2
    let S1 := (ofAlgSpace X1).toSchPseudofunctor
    let S2 := (ofAlgSpace X2).toSchPseudofunctor
    let C1 : Type (u + 1) := CategoryTheory.InducedCategory (AlgebraicSpaceEtaleObject S1)
      (fun A : SchemeChartEtaleObjectData S1 => A.object)
    let C2 : Type (u + 1) := CategoryTheory.InducedCategory (AlgebraicSpaceEtaleObject S2)
      (fun A : SchemeChartEtaleObjectData S2 => A.object)
    let J1 := schemeObjectSite S1
    let J2 := schemeObjectSite S2
    ∃ (hRan : ∀ F : Sqᵒᵖ ⥤ AddCommGrpCat.{u + 1}, p2.op.HasRightKanExtension F)
      (hLan : ∀ F : Sqᵒᵖ ⥤ AddCommGrpCat.{u + 1}, p1.op.HasLeftKanExtension F)
      (hSheafify1 : HasSheafify J1 AddCommGrpCat.{u + 1})
      (hSheafify2 : HasSheafify J2 AddCommGrpCat.{u + 1}),
      letI : ∀ F : Sqᵒᵖ ⥤ AddCommGrpCat.{u + 1}, p2.op.HasRightKanExtension F := hRan
      letI : ∀ F : Sqᵒᵖ ⥤ AddCommGrpCat.{u + 1}, p1.op.HasLeftKanExtension F := hLan
      letI : HasSheafify J1 AddCommGrpCat.{u + 1} := hSheafify1
      letI : HasSheafify J2 AddCommGrpCat.{u + 1} := hSheafify2
      let P1 := (Functor.whiskeringLeft Sqᵒᵖ C1ᵒᵖ AddCommGrpCat.{u + 1}).obj p1.op
      let P2 := (Functor.whiskeringLeft Sqᵒᵖ C2ᵒᵖ AddCommGrpCat.{u + 1}).obj p2.op
      let G1 := Functor.const C1ᵒᵖ
      let G2 := Functor.const C2ᵒᵖ
      let Z1 := (constantSheaf J1 AddCommGrpCat.{u + 1}).obj ↧(ULift.{u + 1} ℤ)
      let Z2 := (constantSheaf J2 AddCommGrpCat.{u + 1}).obj ↧(ULift.{u + 1} ℤ)
      -- the canonical inverse image: sheafification after left Kan extension along `p₁`
      let L' : (C2ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) ⥤ Sheaf J1 AddCommGrpCat.{u + 1} :=
        P2 ⋙ p1.op.lan ⋙ presheafToSheaf J1 AddCommGrpCat.{u + 1}
      let R' : Sheaf J1 AddCommGrpCat.{u + 1} ⥤ (C2ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :=
        sheafToPresheaf J1 AddCommGrpCat.{u + 1} ⋙ P1 ⋙ p2.op.ran
      let cInv : Sheaf J2 AddCommGrpCat.{u + 1} ⥤ Sheaf J1 AddCommGrpCat.{u + 1} :=
        sheafToPresheaf J2 AddCommGrpCat.{u + 1} ⋙ L'
      -- the canonical presheaf-level adjunction: Mathlib's Kan-extension and
      -- sheafification adjunctions, composed
      let adjPre : L' ⊣ R' :=
        (p2.op.ranAdjunction AddCommGrpCat.{u + 1}).comp
          ((p1.op.lanAdjunction AddCommGrpCat.{u + 1}).comp
            (sheafificationAdjunction J1 AddCommGrpCat.{u + 1}))
      ∃ (cStar : Sheaf J1 AddCommGrpCat.{u + 1} ⥤ Sheaf J2 AddCommGrpCat.{u + 1})
        (iStar : cStar ⋙ sheafToPresheaf J2 AddCommGrpCat.{u + 1} ≅ R'),
      -- the canonical adjunction `c⁻¹ ⊣ c_*`, restricted from `adjPre` to sheaves on `J₂`
      let adj : cInv ⊣ cStar :=
        Adjunction.restrictFullyFaithful adjPre
          (fullyFaithfulSheafToPresheaf J2 AddCommGrpCat.{u + 1})
          (Functor.FullyFaithful.id (Sheaf J1 AddCommGrpCat.{u + 1}))
          (Functor.rightUnitor cInv).symm
          (Functor.leftUnitor R' ≪≫ iStar.symm)
      ∃ (hzero : cInv.PreservesZeroMorphisms),
      letI : cInv.PreservesZeroMorphisms := hzero
      ∃ (hPreservesFiniteLimits : PreservesFiniteLimits cInv)
        (hPreservesFiniteColimits : PreservesFiniteColimits cInv)
        (hAdditive : cInv.Additive),
      letI : PreservesFiniteLimits cInv := hPreservesFiniteLimits
      letI : PreservesFiniteColimits cInv := hPreservesFiniteColimits
      letI : cInv.Additive := hAdditive
      ∃ (η : Z2 ⟶ cStar.obj Z1),
        (toSheafify J2 (G2.obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
            (sheafToPresheaf J2 AddCommGrpCat.{u + 1}).map η ≫ (iStar.app Z1).hom =
              ((p2.op.ranAdjunction AddCommGrpCat.{u + 1}).homEquiv
                (G2.obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))
                (P1.obj ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj Z1)))
                (((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p2.op).app
                    (AddCommGrpCat.of (ULift.{u + 1} ℤ))).hom ≫
                  ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p1.op).app
                    (AddCommGrpCat.of (ULift.{u + 1} ℤ))).inv ≫
                  P1.map (toSheafify J1 (G1.obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))))) ∧
        IsIso ((adj.homEquiv Z2 Z1).symm η) ∧
        ∃ (κ : cInv.obj Z2 ≅ Z1),
          κ.hom = (adj.homEquiv Z2 Z1).symm η ∧
          ∃ (θ : ∀ (F : Sheaf J2 AddCommGrpCat.{u + 1}) (n : ℕ),
            Sheaf.H F n →+ Sheaf.H (cInv.obj F) n),
            (∀ {F G : Sheaf J2 AddCommGrpCat.{u + 1}} (f : F ⟶ G)
              (n : ℕ) (x : Sheaf.H F n),
              θ G n ((Sheaf.H.map f n) x) =
                (Sheaf.H.map (cInv.map f) n) (θ F n x)) ∧
            (∀ (T : ShortComplex (Sheaf J2 AddCommGrpCat.{u + 1}))
              (hT : T.ShortExact) (n0 n1 : ℕ) (hn : n0 + 1 = n1)
              (x : Sheaf.H T.X₃ n0),
              ∃ (hInvT : (ShortComplex.map T cInv).ShortExact),
                θ T.X₁ n1 (Sheaf.H.δ hT n0 n1 hn x) =
                  Sheaf.H.δ hInvT n0 n1 hn (θ T.X₃ n0 x)) ∧
            (∀ (F : Sheaf J2 AddCommGrpCat.{u + 1}) (n : ℕ)
              (x : Sheaf.H F n),
              θ F n x =
                (Abelian.Ext.mk₀ κ.inv).comp
                  (x.mapExactFunctor cInv) (zero_add n)) ∧
            (∀ (F : Sheaf J2 AddCommGrpCat.{u + 1}) (x : Sheaf.H F 0),
              Abelian.Ext.addEquiv₀ (θ F 0 x) =
                κ.inv ≫ (cInv.map (Abelian.Ext.addEquiv₀ x))) ∧
            (∀ (ψ : ∀ (F : Sheaf J2 AddCommGrpCat.{u + 1}) (n : ℕ),
                Sheaf.H F n →+ Sheaf.H (cInv.obj F) n),
              (∀ {F G : Sheaf J2 AddCommGrpCat.{u + 1}} (f : F ⟶ G)
                (n : ℕ) (x : Sheaf.H F n),
                ψ G n ((Sheaf.H.map f n) x) =
                  (Sheaf.H.map (cInv.map f) n) (ψ F n x)) →
              (∀ (T : ShortComplex (Sheaf J2 AddCommGrpCat.{u + 1}))
                (hT : T.ShortExact) (n0 n1 : ℕ) (hn : n0 + 1 = n1)
                (x : Sheaf.H T.X₃ n0),
                ∃ (hInvT : (ShortComplex.map T cInv).ShortExact),
                  ψ T.X₁ n1 (Sheaf.H.δ hT n0 n1 hn x) =
                    Sheaf.H.δ hInvT n0 n1 hn (ψ T.X₃ n0 x)) →
              (∀ (F : Sheaf J2 AddCommGrpCat.{u + 1}) (x : Sheaf.H F 0),
                Abelian.Ext.addEquiv₀ (ψ F 0 x) =
                  κ.inv ≫ (cInv.map (Abelian.Ext.addEquiv₀ x))) →
              ψ = θ) := by
  classical
  let B := inverseImageSquareCategory X1 X2 c
  let Sq := B.1
  let p1 := B.2.1
  let p2 := B.2.2
  let S1 := (ofAlgSpace X1).toSchPseudofunctor
  let S2 := (ofAlgSpace X2).toSchPseudofunctor
  let C1 : Type (u + 1) := CategoryTheory.InducedCategory (AlgebraicSpaceEtaleObject S1)
    (fun A : SchemeChartEtaleObjectData S1 => A.object)
  let C2 : Type (u + 1) := CategoryTheory.InducedCategory (AlgebraicSpaceEtaleObject S2)
    (fun A : SchemeChartEtaleObjectData S2 => A.object)
  let J1 := schemeObjectSite S1
  let J2 := schemeObjectSite S2
  obtain ⟨hRan, hLan, hSheafify1, hSheafify2, cStar, iStar, hzero,
    hPreservesFiniteLimits, hPreservesFiniteColimits, hAdditive, η, hη, hηIso, κ, hκ⟩ :=
      etaleCohomologyPullbackSiteData X1 X2 c
  letI : ∀ F : Sqᵒᵖ ⥤ AddCommGrpCat.{u + 1}, p2.op.HasRightKanExtension F := hRan
  letI : ∀ F : Sqᵒᵖ ⥤ AddCommGrpCat.{u + 1}, p1.op.HasLeftKanExtension F := hLan
  letI : HasSheafify J1 AddCommGrpCat.{u + 1} := hSheafify1
  letI : HasSheafify J2 AddCommGrpCat.{u + 1} := hSheafify2
  let P2 := (Functor.whiskeringLeft Sqᵒᵖ C2ᵒᵖ AddCommGrpCat.{u + 1}).obj p2.op
  let L' : (C2ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) ⥤ Sheaf J1 AddCommGrpCat.{u + 1} :=
    P2 ⋙ p1.op.lan ⋙ presheafToSheaf J1 AddCommGrpCat.{u + 1}
  let cInv : Sheaf J2 AddCommGrpCat.{u + 1} ⥤ Sheaf J1 AddCommGrpCat.{u + 1} :=
    sheafToPresheaf J2 AddCommGrpCat.{u + 1} ⋙ L'
  letI : cInv.PreservesZeroMorphisms := hzero
  letI : PreservesFiniteLimits cInv := hPreservesFiniteLimits
  letI : PreservesFiniteColimits cInv := hPreservesFiniteColimits
  letI : cInv.Additive := hAdditive
  let θ := fun F n => Sheaf.H.pullback cInv κ.inv F n
  refine ⟨hRan, hLan, hSheafify1, hSheafify2, cStar, iStar, hzero,
    hPreservesFiniteLimits, hPreservesFiniteColimits, hAdditive, η, hη, hηIso, κ, hκ,
    θ, ?_, ?_, ?_, ?_, ?_⟩
  · intro F G f n x
    change Sheaf.H.pullback cInv κ.inv G n (Sheaf.H.map f n x) =
      Sheaf.H.map (cInv.map f) n (Sheaf.H.pullback cInv κ.inv F n x)
    exact CategoryTheory.Sheaf.H.pullback_naturality cInv κ.inv f x
  · intro T hT n₀ n₁ hn x
    refine ⟨hT.map_of_exact cInv, ?_⟩
    change Sheaf.H.pullback cInv κ.inv T.X₁ n₁ (Sheaf.H.δ hT n₀ n₁ hn x) =
      Sheaf.H.δ (hT.map_of_exact cInv) n₀ n₁ hn
        (Sheaf.H.pullback cInv κ.inv T.X₃ n₀ x)
    exact CategoryTheory.Sheaf.H.pullback_δ cInv κ.inv hT n₀ n₁ hn x
  · intro F n x
    change Sheaf.H.pullback cInv κ.inv F n x =
      (Abelian.Ext.mk₀ κ.inv).comp (x.mapExactFunctor cInv) (zero_add n)
    exact CategoryTheory.Sheaf.H.pullback_apply cInv κ.inv x
  · intro F x
    change Abelian.Ext.addEquiv₀ (Sheaf.H.pullback cInv κ.inv F 0 x) =
      κ.inv ≫ cInv.map (Abelian.Ext.addEquiv₀ x)
    exact CategoryTheory.Sheaf.H.addEquiv₀_pullback cInv κ.inv x
  · intro ψ hNat hδ hzero
    exact sheafExtPullback_unique cInv κ ψ hNat hδ hzero

end HodgeAtoms.Stack
