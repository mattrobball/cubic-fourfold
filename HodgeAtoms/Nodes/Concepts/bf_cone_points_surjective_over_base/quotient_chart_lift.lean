module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
import HodgeAtoms.Nodes.Concepts.bf_cone_points_surjective_over_base.total_category_lifts
import HodgeAtoms.Nodes.Concepts.bf_cone_points_surjective_over_base.quotient_object_section_iso
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import TauCeti.AlgebraicGeometry.Sites.FppfAlgClosed

/-!
# The bundle of a cone witness reaches every geometric point of the quotient

A quotient object over the spectrum of an algebraically closed field has a section, because every
covering sieve there is maximal. Its image is a section of the bundle sheaf, that is, a point of
the total space of the bundle.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite CategoryTheory.Pseudofunctor

namespace HodgeAtoms.Stack

/-- A section over a representing object of a category of elements is the pullback of the universal
section. -/
private theorem exists_iso_of_represents {𝒴 𝒳 : Type*} [Category* 𝒴] [Category* 𝒳] (p : 𝒴 ⥤ 𝒳)
    (Γ : 𝒳ᵒᵖ ⥤ Type*) (u : (p.op ⋙ Γ).sections) (hE : (sectionElementsPrecomp p.op Γ u).IsEquivalence)
    (U : 𝒳) (b : Γ.obj (op U)) :
    ∃ (y : 𝒴) (φ : p.obj y ≅ U), Γ.map φ.hom.op b = u.1 (op y) := by
  let E := sectionElementsPrecomp p.op Γ u
  let e := Γ.elementsMk (op U) b
  let y := E.objPreimage e
  let θ : e ≅ Γ.elementsMk (op (p.obj y.unop)) (u.1 y) :=
    (E.objObjPreimageIso e).symm ≪≫ eqToIso (sectionElementsPrecomp_obj p.op Γ u y)
  exact ⟨y.unop, ((CategoryOfElements.π Γ).mapIso θ).unop, θ.hom.2⟩

/-- An object of the total category of the presheaf `P`, viewed as a pseudofunctor, is isomorphic
to a section `b` over `U` as soon as an isomorphism of the bases carries `b` to its point. -/
private theorem nonempty_iso_of_point {𝒞 : Type 1} [Category.{0} 𝒞] (P : 𝒞ᵒᵖ ⥤ Type)
    (w : (((Pseudofunctor.ofPresheaf.{1} P).comp (catObjectULift.{1})).comp
      (catULift.{1})).CoGrothendieck) (B : 𝒞) (hB : w.base = B) (v : P.obj (op B))
    (hv : HEq (pt P (show ULift.{1} ((Pseudofunctor.ofPresheaf.{1} P).obj ⟨op w.base⟩) from
      w.fiber).down) v) (U : 𝒞) (φ : B ≅ U) (b : P.obj (op U)) (hφ : P.map φ.hom.op b = v) :
    Nonempty (w ≅ ⟨U, ULift.up (ULift.up (Discrete.mk b))⟩) := by
  have hF : ∀ S : 𝒞ᵒᵖ, IsGroupoid ((((Pseudofunctor.ofPresheaf.{1} P).comp
      (catObjectULift.{1})).comp (catULift.{1})).obj ⟨S⟩) := by
    refine fun S => ⟨?_⟩
    rintro ⟨⟨⟨a⟩⟩⟩ ⟨⟨⟨b⟩⟩⟩ f
    obtain rfl : a = b := Discrete.eq_of_hom f.down
    exact ⟨⟨f, rfl, rfl⟩⟩
  obtain ⟨B', x⟩ := w
  obtain rfl : B' = B := hB
  obtain ⟨⟨⟨x⟩⟩⟩ := x
  have hx : P.map φ.hom.op b = x := hφ.trans (eq_of_heq hv).symm
  subst hx
  let f : (⟨B', ULift.up (ULift.up (Discrete.mk (P.map φ.hom.op b)))⟩ :
      (((Pseudofunctor.ofPresheaf.{1} P).comp (catObjectULift.{1})).comp
        (catULift.{1})).CoGrothendieck) ⟶ ⟨U, ULift.up (ULift.up (Discrete.mk b))⟩ :=
    ⟨φ.hom, 𝟙 _⟩
  have hf : IsIso f := totalCategory_isIso_of_isIso_base hF f (inferInstanceAs (IsIso φ.hom))
  exact ⟨asIso f⟩

variable {K : Type} [Field K]

set_option maxRecDepth 2000 in
/-- Every object of the ambient cone stack of a cone witness over the spectrum of an algebraically
closed field is, up to isomorphism, the image of a point of the bundle. -/
theorem BehrendFantechiConeWitness.exists_bundle_point
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    {hX : IsSeparatedDMFiniteType X} {hB : SmoothAlgebraicStackOfDimension B b}
    {p : StackOver.Hom X B} {E : RelativePerfectObstructionTheory p.left hX.1 hB.1}
    (witness : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    {L : Type} [Field L] [IsAlgClosed L]
    (v : witness.presentation.ambient.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of L))⟩) :
    ∃ w : witness.V₁.total.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of L))⟩,
      Nonempty (((witness.bundleEq ▸ witness.presentation.quotient).left.app
        ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj w ≅ v) := by
  let J := (CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology
  let y : witness.presentation.ambient.X.toSchPseudofunctor.CoGrothendieck :=
    ⟨Spec (CommRingCat.of L), v⟩
  let z := witness.quotientChartEquiv.functor.obj y
  let U : X.X.toSchPseudofunctor.CoGrothendieck := z.base
  -- the quotient object has a section over `U`
  have hU : U.base ≅ Spec (CommRingCat.of L) :=
    (CoGrothendieck.forget X.X.toSchPseudofunctor).mapIso (witness.quotientHeQ.app y)
  have hsec : z.fiber.torsor.sheaf.obj.sections.Nonempty := by
    apply Sheaf.Torsor.nonempty_sections_of_isTerminal_of_id_mem z.fiber.torsor
      (T := Over.mk (𝟙 U)) Over.mkIdTerminal
    intro S hS
    have htop : ∀ T ∈ J U, T = ⊤ := fun T hT => by
      have h1 := totalCategory_functorPushforward_mem (fun S => X.X.isGroupoid S.unop)
        Scheme.fppfTopology hT
      have h2 := Scheme.eq_top_of_mem_fppfTopology_of_isAlgClosed L _
        (Scheme.fppfTopology.pullback_stable hU.inv h1)
      refine totalCategory_sieve_eq_top (fun S => X.X.isGroupoid S.unop) T ?_
      have h3 : ((T.functorPushforward (CoGrothendieck.forget X.X.toSchPseudofunctor)).pullback
          hU.inv).arrows hU.hom := by rw [h2]; trivial
      exact hU.hom_inv_id ▸ h3
    rw [(GrothendieckTopology.forall_mem_over_eq_top_iff J (Over.mk (𝟙 U))).mpr htop S hS]
    trivial
  obtain ⟨s, -⟩ := hsec
  -- its image is a section of the bundle sheaf, hence a point of the bundle
  let c := z.fiber.toB (Over.mk (𝟙 U)) (s (op (Over.mk (𝟙 U))))
  obtain ⟨y₁, φ, hφ⟩ := exists_iso_of_represents (CoGrothendieck.map witness.V₁.proj) _
    witness.V₁.universal witness.V₁.represents U c
  obtain ⟨e₁⟩ := nonempty_iso_of_point _ (witness.quotientChartSections.obj y₁) _
    (congrFun (congrArg Functor.obj witness.quotientSectionProjection) y₁) _
    (witness.quotientUniversalSection y₁) U φ c hφ
  obtain ⟨e₂⟩ := quotientObject_nonempty_iso_of_trivialization z.fiber
    (s (op (Over.mk (𝟙 U)))) (witness.quotientTrivialization U (ULift.up (ULift.up (Discrete.mk c))))
  let qMap : StackInGroupoids.Hom witness.V₁.total witness.presentation.ambient.X :=
    (witness.bundleEq ▸ witness.presentation.quotient).left
  let e : (CoGrothendieck.map qMap).obj y₁ ≅ y :=
    witness.quotientChartEquiv.functor.preimageIso
      (witness.quotientCommutation.app y₁ ≪≫
        (CoGrothendieck.map witness.quotientChartMap).mapIso e₁ ≪≫
        (CoGrothendieck.ι _ U).mapIso e₂)
  -- move the point to the given base
  let t : y₁.base ≅ Spec (CommRingCat.of L) :=
    (CoGrothendieck.forget witness.presentation.ambient.X.toSchPseudofunctor).mapIso e
  let y₂ : witness.V₁.total.toSchPseudofunctor.CoGrothendieck :=
    ⟨Spec (CommRingCat.of L), (witness.V₁.total.toSchPseudofunctor.map t.inv.op.toLoc).toFunctor.obj
      y₁.fiber⟩
  let m : y₂ ⟶ y₁ := ⟨t.inv, 𝟙 _⟩
  exact ⟨y₂.fiber, totalCategory_nonempty_iso_of_base_eq_id
    (fun S => witness.presentation.ambient.X.isGroupoid S.unop)
    ((CoGrothendieck.map qMap).map m ≫ e.hom) t.inv_hom_id⟩

end HodgeAtoms.Stack
