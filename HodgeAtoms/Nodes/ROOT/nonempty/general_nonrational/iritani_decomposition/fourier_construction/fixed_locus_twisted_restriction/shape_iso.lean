module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape.api
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)

open CategoryTheory.Limits IsLocalRing
/-- Transport a decomposition along an isomorphism of marked maps. -/
theorem bigJFixed_shape_iso (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) {m : ℕ} {G H : MarkedMapObject Y.over.hom (𝟙 S) (m+1)}
    (p : G ⟶ H)
    (g : Σ t : ℕ, effectiveNumericalCurveClasses F.over.hom × (Fin m → Fin t) ×
        (Fin t → effectiveNumericalCurveClasses Y.over.hom))
    (h : IsBigJFixedShape Y F i G g) : IsBigJFixedShape Y F i H g := by
  rw [IsBigJFixedShape_iff] at h ⊢
  obtain ⟨A,a,hs,hd,ha,hp,hm,hl,hr,Z,hdis,hcov,hZ⟩ := h
  let c := p.iso.hom.hom
  let f := c.curve.hom
  have : IsIso f := by
    refine ⟨p.iso.inv.hom.curve.hom,?_,?_⟩
    · exact congrArg (fun q => q.hom.curve.hom) p.iso.hom_inv_id
    · exact congrArg (fun q => q.hom.curve.hom) p.iso.inv_hom_id
  let X := G.of.obj.curve
  let W := H.of.obj.curve
  let l := G.of.obj.map ≫ pullback.fst _ _
  let r := H.of.obj.map ≫ pullback.fst _ _
  have base : f ≫ W.toBase = X.toBase := c.curve.hom_comp_toBase
  have mark (j) : X.marking j ≫ f = W.marking j := c.curve.marking_comp_hom j
  have map : f ≫ r = l := by
    rw [show r = H.of.obj.map ≫ pullback.fst _ _ from rfl,← Category.assoc,c.hom_comp_map]
  have ran {B : Scheme.{0}} (b : B ⟶ X.total) : Set.range (b ≫ f) = f '' Set.range b :=
    Set.range_comp f b
  have inj : Function.Injective f := f.homeomorph.injective
  have sur : Function.Surjective f := f.homeomorph.surjective
  refine ⟨A,a ≫ f,hs,hd,inferInstance,?_,?_,?_,?_,fun j => f '' Z j,?_,?_,?_⟩
  · rw [Category.assoc,base,hp]
  · rw [Category.assoc,map,hm]
  · rw [← Category.assoc,hl,mark]
  · let x := X.marking (Fin.last m) (closedPoint ℂ)
    have hx : x ∈ l ⁻¹' Set.range i.left := by
      apply connectedComponentIn_subset _ x
      rw [← hr]
      exact ⟨_,congrArg (fun q : S ⟶ X.total => q (closedPoint ℂ)) hl⟩
    have he : f '' (l ⁻¹' Set.range i.left) = r ⁻¹' Set.range i.left := by
      rw [← map]
      exact Set.image_preimage_eq (r ⁻¹' Set.range i.left) sur
    rw [ran,hr,show f '' connectedComponentIn (l ⁻¹' Set.range i.left) x =
      connectedComponentIn (f '' (l ⁻¹' Set.range i.left)) (f x) from
        f.homeomorph.image_connectedComponentIn hx,he,← mark]
    rfl
  · exact fun u v ne => (Set.disjoint_image_iff inj).mpr (hdis u v ne)
  · rw [ran,← Set.image_iUnion,← Set.image_union,hcov,Set.image_univ,sur.range_eq]
  · intro u
    have old := hZ u
    dsimp only at old ⊢
    split_ifs at old ⊢
    · exact ⟨by rw [old.1,Set.image_empty],by rw [← Category.assoc,old.2,mark]⟩
    obtain ⟨B,b,st,deg,hb,bb,mb,rb,meet,last,marks⟩ := old
    refine ⟨B,b ≫ f,st,deg,inferInstance,?_,?_,?_,?_,?_,?_⟩
    · rw [Category.assoc,base,bb]
    · rw [Category.assoc,map,mb]
    · rw [ran,rb]
    · rw [ran,← Set.image_inter inj,meet,← Category.assoc,ran]
    · rw [← Category.assoc,last,Category.assoc]
    · intro j
      rw [← Category.assoc,marks,mark]
end HodgeAtoms
