module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.preimage
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.stable_base
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.transport
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.principal_cartesian
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target.stable
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_full_faithful
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torus_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- A principal chart for a family on the second associated bundle
lifts to the first associated bundle on the same original stable map. -/
theorem mixedFamilyTransport_preimage
    (X : SmoothProjectiveComplexVariety) (n : ℕ)
    {m r : ℕ} {v d v' d' : ℤ} (a : EdidinGrahamStablePair (K := ℂ) m v d)
    (b : EdidinGrahamStablePair (K := ℂ) r v' d')
    (Y : Over a.pair.quotient.left) (Z : Over b.pair.quotient.left)
    (c : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (c' : b.pair.torsorObject.E ⊗ X.over ⟶ (Over.map b.pair.quotient.hom).obj Z)
    {K : Over S} {actU : K ⊗ a.pair.torsorObject.E ⟶ a.pair.torsorObject.E}
    {actX : K ⊗ X.over ⟶ X.over}
    (hassoc : IsAlgebraicAssociatedBundle actU actX a.pair.torsorObject.π Y c)
    (hsq : IsPullback c'.left (fst b.pair.torsorObject.E X.over).left Z.hom b.pair.torsorObject.π.left)
    (l : a.pair.torsorObject.E ⟶ b.pair.torsorObject.E) (u : Y.left ⟶ Z.left)
    (hc : c.left ≫ u = (l ▷ X.over).left ≫ c'.left) :
    let D := sliceExtension (stableMapSlicePseudofunctor Y.hom n)
    let E := sliceExtension (stableMapSlicePseudofunctor Z.hom n)
    ∀ (α : D ⟶ E),
      (∀ V : Scheme.{0}, ∀ x : D.obj ⟨op V⟩,
        let z := (α.app ⟨op V⟩).toFunctor.obj x
        let ξ := x.val.fiber.obj.of.obj
        let ζ := z.val.fiber.obj.of.obj
        let h : z.val.base.left = x.val.base.left := z.property.trans x.property.symm
        ∃ k : ζ.curve.total ≅ ξ.curve.total,
          k.hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom h ∧
          (∀ i, ζ.curve.marking i ≫ k.hom = eqToHom h ≫ ξ.curve.marking i) ∧
          ζ.map ≫ pullback.fst Z.hom z.val.base.hom =
            k.hom ≫ ξ.map ≫ pullback.fst Y.hom x.val.base.hom ≫ u) →
      let U := a.pair.torsorObject.E
      ∀ (V : Scheme.{0}) (w : V ⟶ U.left) (z : E.obj ⟨op V⟩)
        (x : (stableMapObjectProperty X.structureMap n).fullsubcategory.CoGrothendieck)
        (hx : x.base.left = V),
        let ξ := x.fiber.obj.of.obj
        let ζ := z.val.fiber.obj.of.obj
        let h : z.val.base.left = V := z.property
        ∀ k : ζ.curve.total ≅ ξ.curve.total,
          k.hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom (h.trans hx.symm) →
          (∀ l, ζ.curve.marking l ≫ k.hom = eqToHom (h.trans hx.symm) ≫ ξ.curve.marking l) →
          ∀ j : ξ.curve.total ⟶ (b.pair.torsorObject.E ⊗ X.over).left,
            j ≫ (SemiCartesianMonoidalCategory.fst b.pair.torsorObject.E X.over).left =
              ξ.curve.toBase ≫ eqToHom hx ≫ w ≫ l.left →
            j ≫ (SemiCartesianMonoidalCategory.snd b.pair.torsorObject.E X.over).left =
              ξ.map ≫ pullback.fst X.structureMap x.base.hom →
            ζ.map ≫ pullback.fst Z.hom z.val.base.hom = k.hom ≫ j ≫ c'.left →
            ∃ y : D.obj ⟨op V⟩, Nonempty ((α.app ⟨op V⟩).toFunctor.obj y ≅ z) ∧
              let ξ := x.fiber.obj.of.obj
              let ζ := y.val.fiber.obj.of.obj
              let h : y.val.base.left = V := y.property
              ∃ k : ζ.curve.total ≅ ξ.curve.total,
                k.hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom (h.trans hx.symm) ∧
                (∀ l, ζ.curve.marking l ≫ k.hom = eqToHom (h.trans hx.symm) ≫ ξ.curve.marking l) ∧
                ∃ j : ξ.curve.total ⟶ (U ⊗ X.over).left,
                  j ≫ (SemiCartesianMonoidalCategory.fst U X.over).left =
                    ξ.curve.toBase ≫ eqToHom hx ≫ w ∧
                  j ≫ (SemiCartesianMonoidalCategory.snd U X.over).left =
                    ξ.map ≫ pullback.fst X.structureMap x.base.hom ∧
                  ζ.map ≫ pullback.fst Y.hom y.val.base.hom = k.hom ≫ j ≫ c.left := by
  intro D E α hα U V w z x hx ξ ζ h k hk hm j ju jx jy
  subst V
  rw [eqToHom_refl, Category.id_comp] at ju
  have hw : w ≫ a.pair.torsorObject.E.hom = x.base.hom := by
    haveI := Flat.epi_of_flat_of_surjective ξ.curve.toBase
    apply (cancel_epi ξ.curve.toBase).mp
    have he := congrArg (fun b => j ≫ b)
      ((Over.w (SemiCartesianMonoidalCategory.fst b.pair.torsorObject.E X.over)).trans
        (Over.w (SemiCartesianMonoidalCategory.snd b.pair.torsorObject.E X.over)).symm)
    dsimp only at he
    rw [← Category.assoc, ju, ← Category.assoc j, jx] at he
    have hproj : (ξ.map ≫ pullback.fst X.structureMap x.base.hom) ≫ X.structureMap =
        ξ.curve.toBase ≫ x.base.hom := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, ξ.w]
    have hfin : (ξ.curve.toBase ≫ (w ≫ l.left)) ≫ b.pair.torsorObject.E.hom =
        ξ.curve.toBase ≫ x.base.hom := he.trans hproj
    rw [← hfin]
    simp only [Category.assoc, Over.w l]
  obtain ⟨f, hf, hs, j', hj'u, hj'x, hj'cov⟩ :=
    associatedBundleStableTest hassoc x.base.hom w hw ξ x.fiber.property
  let y : D.obj ⟨op x.base.left⟩ := SliceExtension.mk (w ≫ a.pair.torsorObject.π.left)
    ⟨⟨⟨⟨ξ.curve, f, hf⟩, x.fiber.obj.of.property⟩⟩, hs⟩
  obtain ⟨k', hk', hm', hey⟩ := hα x.base.left y
  have hf1 : (l ▷ X.over).left ≫ (SemiCartesianMonoidalCategory.fst b.pair.torsorObject.E X.over).left =
      (SemiCartesianMonoidalCategory.fst a.pair.torsorObject.E X.over).left ≫ l.left :=
    congrArg Over.Hom.left (whiskerRight_fst l X.over)
  have hs1 : (l ▷ X.over).left ≫ (SemiCartesianMonoidalCategory.snd b.pair.torsorObject.E X.over).left =
      (SemiCartesianMonoidalCategory.snd a.pair.torsorObject.E X.over).left :=
    congrArg Over.Hom.left (whiskerRight_snd l X.over)
  haveI := stableMapObjectProperty_isClosed X.structureMap n
  haveI := stableMapObjectProperty_isClosed Z.hom n
  obtain ⟨i⟩ := associatedFamilyPreimage b.pair.torsorObject.E X.over Z c'.left
    (stableMapObjectProperty X.structureMap n) (stableMapObjectProperty Z.hom n)
    (w ≫ l.left) b.pair.torsorObject.π.left hsq
    (x := x) (x' := x) (z := z) (z' := (α.app ⟨op x.base.left⟩).toFunctor.obj y)
    rfl rfl (Iso.refl x) (by rfl)
    ⟨k, hk, hm, j, by simpa only [Category.assoc, eqToHom_refl, Category.id_comp] using ju, jx, jy⟩
    ⟨k', hk', hm', j' ≫ (l ▷ X.over).left,
      by rw [Category.assoc, hf1, ← Category.assoc, hj'u]
         simp only [Category.assoc, eqToHom_refl, Category.id_comp]
         rfl,
      by rw [Category.assoc, hs1, hj'x],
      by rw [hey]
         change k'.hom ≫ f ≫ pullback.fst Y.hom (w ≫ a.pair.torsorObject.π.left) ≫ u =
           k'.hom ≫ (j' ≫ (l ▷ X.over).left) ≫ c'.left
         rw [← Category.assoc _ _ u, hj'cov]
         simp only [Category.assoc, hc]⟩
  refine ⟨y, ⟨i.symm⟩, Iso.refl _, ?_, ?_, j', ?_, ?_, ?_⟩
  · change 𝟙 _ ≫ ξ.curve.toBase = ξ.curve.toBase ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]
  · intro l
    change ξ.curve.marking l ≫ 𝟙 _ = 𝟙 _ ≫ ξ.curve.marking l
    rw [Category.comp_id, Category.id_comp]
  · change j' ≫ (SemiCartesianMonoidalCategory.fst a.pair.torsorObject.E X.over).left =
      ξ.curve.toBase ≫ 𝟙 _ ≫ w
    rw [hj'u, Category.id_comp]
  · change j' ≫ (SemiCartesianMonoidalCategory.snd a.pair.torsorObject.E X.over).left =
      ξ.map ≫ pullback.fst X.structureMap x.base.hom
    exact hj'x
  · change f ≫ pullback.fst Y.hom (w ≫ a.pair.torsorObject.π.left) = 𝟙 _ ≫ j' ≫ c.left
    rw [Category.id_comp]
    exact hj'cov

end HodgeAtoms
