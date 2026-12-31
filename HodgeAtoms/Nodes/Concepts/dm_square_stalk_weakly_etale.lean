module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.RingTheory.Etale.Weakly
import HodgeAtoms.Nodes.Concepts.etale_chart_cube
import HodgeAtoms.Nodes.Concepts.etale_chart_leg_stalk
import HodgeAtoms.Nodes.Concepts.weakly_etale_tensor_of_chart_cube
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.repEtale_to_repSmooth
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_etale_stalk_iso_of_chart
import TauCeti.RingTheory.Etale.Weakly
import TauCeti.RingTheory.StrictHenselization.IndEtale

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory TensorProduct

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A ring which is identified with a strict henselization compatibly with a germ map is weakly
étale over the local ring, also after an isomorphism of rings. -/
private theorem weaklyEtale_germ_of_iso {R Ω : Type u} [CommRing R] [CommRing Ω] [Algebra R Ω]
    {A B : CommRingCat.{u + 1}} (E : A ≅ B)
    (i : A ≃+* TauCeti.StrictHenselization.algebra R Ω) (ι : R →+* A)
    (hi : i.toRingHom.comp ι = algebraMap R (TauCeti.StrictHenselization.algebra R Ω)) :
    @Algebra.WeaklyEtale _ _ _ _ ((E.commRingCatIsoToRingEquiv.symm.trans i).toRingHom.comp
      (E.hom.hom.comp ι)).toAlgebra := by
  have h : (E.commRingCatIsoToRingEquiv.symm.trans i).toRingHom.comp (E.hom.hom.comp ι) =
      algebraMap R (TauCeti.StrictHenselization.algebra R Ω) := by
    rw [← hi]
    refine RingHom.ext fun a => congrArg i ?_
    exact E.commRingCatIsoToRingEquiv.symm_apply_apply (ι a)
  rw [h]
  have h' : (algebraMap R (TauCeti.StrictHenselization.algebra R Ω)).toAlgebra =
      inferInstanceAs (Algebra R (TauCeti.StrictHenselization.algebra R Ω)) :=
    Algebra.algebra_ext _ _ fun _ => rfl
  rw [h']
  infer_instance

/-- Naturality of the identification of stalk functors, with an isomorphism inserted. -/
private theorem stalk_naturality_with_iso {C D : Type*} [Category C] [Category D]
    {A : Type*} [Category A] {Q : C ⥤ A} {L : C ⥤ D} {P : D ⥤ A} (E : Q ≅ L ⋙ P) {a b : C}
    (h : a ⟶ b) {c : D} (δ : c ≅ L.obj a) {K : A} (κ : K ⟶ Q.obj a) :
    (κ ≫ E.hom.app a ≫ P.map δ.inv) ≫ P.map (δ.hom ≫ L.map h) = (κ ≫ Q.map h) ≫ E.hom.app b := by
  have e₁ : P.map δ.inv ≫ P.map (δ.hom ≫ L.map h) = P.map (L.map h) := by
    rw [← P.map_comp, δ.inv_hom_id_assoc]
  have e₂ : Q.map h ≫ E.hom.app b = E.hom.app a ≫ P.map (L.map h) := E.hom.naturality h
  rw [Category.assoc, Category.assoc, Category.assoc, e₁, e₂]

/-- Let a 2-commutative square of Deligne–Mumford stacks, with sides `ρX : U → X`, `f : X → S`,
`ρV : U → V`, `v : V → S`, be étale over the 2-fibre product `X ×_S V`, and let `p` be the point of
the small étale site of `U` at a geometric point. Let `δ` be an isomorphism between the two inverse
images on `U` of the structure sheaf of `S`, compatible with the maps to the structure sheaf of `U`.
If the stalk at `p` of the structure map of `ρX` is injective, then the map from the tensor product
of the stalks of the inverse images of the structure sheaves of `X` and `V`, over the stalk of the
inverse image of the structure sheaf of `S`, to the stalk of the structure sheaf of `U` is weakly
étale. -/
@[blueprint "dm_square_stalk_weakly_etale"]
theorem dmSquare_stalk_weaklyEtale {X S V U : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (v : StackInGroupoids.Hom V S) (ρX : StackInGroupoids.Hom U X)
    (ρV : StackInGroupoids.Hom U V)
    (σ : Iso (C := (U.toSchPseudofunctor ⟶ S.toSchPseudofunctor)) (ρX ≫ f) (ρV ≫ v))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hV : IsDeligneMumford V)
    (hU : IsDeligneMumford U)
    (hσ : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f v ρX ρV σ))
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology U.toSchPseudofunctor))
    (x : GeometricPoint U) (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    (δ : (Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism ρX hX hU).geometric).obj
        ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism f hS hX).geometric).obj
          (structureSheafCommRing S.toSchPseudofunctor)) ≅
      (Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism ρV hV hU).geometric).obj
        ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism v hS hV).geometric).obj
          (structureSheafCommRing S.toSchPseudofunctor)))
    (hδ : (Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism ρX hX hU).geometric).map
          (inducedEtaleRingedToposMorphism f hS hX).structureMap ≫
        (inducedEtaleRingedToposMorphism ρX hX hU).structureMap =
      (δ.hom ≫ (Sheaf.ringedInverseImage
          (inducedEtaleRingedToposMorphism ρV hV hU).geometric).map
          (inducedEtaleRingedToposMorphism v hS hV).structureMap) ≫
        (inducedEtaleRingedToposMorphism ρV hV hU).structureMap)
    (hinj : Function.Injective ((p.sheafFiber (A := CommRingCat.{u + 1})).map
      (inducedEtaleRingedToposMorphism ρX hX hU).structureMap).hom) :
    letI := ((p.sheafFiber (A := CommRingCat.{u + 1})).map
      ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism ρX hX hU).geometric).map
        (inducedEtaleRingedToposMorphism f hS hX).structureMap)).hom.toAlgebra
    letI := ((p.sheafFiber (A := CommRingCat.{u + 1})).map
      (δ.hom ≫ (Sheaf.ringedInverseImage
        (inducedEtaleRingedToposMorphism ρV hV hU).geometric).map
          (inducedEtaleRingedToposMorphism v hS hV).structureMap)).hom.toAlgebra
    ∀ φ : (p.sheafFiber (A := CommRingCat.{u + 1})).obj
          ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism ρX hX hU).geometric).obj
            (structureSheafCommRing X.toSchPseudofunctor)) ⊗[
          (p.sheafFiber (A := CommRingCat.{u + 1})).obj
            ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism ρX hX hU).geometric).obj
              ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism f hS hX).geometric).obj
                (structureSheafCommRing S.toSchPseudofunctor)))]
          (p.sheafFiber (A := CommRingCat.{u + 1})).obj
            ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism ρV hV hU).geometric).obj
              (structureSheafCommRing V.toSchPseudofunctor)) →+*
        (p.sheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing U.toSchPseudofunctor),
      φ.comp Algebra.TensorProduct.includeLeftRingHom =
        ((p.sheafFiber (A := CommRingCat.{u + 1})).map
          (inducedEtaleRingedToposMorphism ρX hX hU).structureMap).hom →
      φ.comp Algebra.TensorProduct.includeRight.toRingHom =
        ((p.sheafFiber (A := CommRingCat.{u + 1})).map
          (inducedEtaleRingedToposMorphism ρV hV hU).structureMap).hom →
      @Algebra.WeaklyEtale _ _ _ _ φ.toAlgebra := by
  let _ := ((p.sheafFiber (A := CommRingCat.{u + 1})).map
    ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism ρX hX hU).geometric).map
      (inducedEtaleRingedToposMorphism f hS hX).structureMap)).hom.toAlgebra
  let _ := ((p.sheafFiber (A := CommRingCat.{u + 1})).map
    (δ.hom ≫ (Sheaf.ringedInverseImage
      (inducedEtaleRingedToposMorphism ρV hV hU).geometric).map
        (inducedEtaleRingedToposMorphism v hS hV).structureMap)).hom.toAlgebra
  intro φ hφX hφV
  obtain ⟨C⟩ := nonempty_etaleChartCube f v ρX ρV σ hX hS hV hU hσ
  obtain ⟨t, ⟨ηT⟩⟩ := SmoothAtlas.lift_geometricPoint
    (⟨C.U₀, C.aU, repEtale_to_repSmooth C.aU C.etale_aU, C.surjective_aU⟩ :
      SmoothAtlas U.toSchPseudofunctor) x.K
    ((x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
      (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
  obtain ⟨ξ, z, hz, ιU, iU, -, gU, hiU, -, -⟩ :=
    stackEtaleStalkIso_of_chart hU p x e C.U₀ C.aU C.etale_aU t ηT
  obtain ⟨qX, eX, EX, ηX, ιX, iX, gX, hiX, sqX⟩ :=
    exists_chartLeg_stalk ρX hX hU p x e C.aX C.etale_aX C.aU C.etale_aU C.k C.cellUX t ηT
      ξ z hz ιU gU
  obtain ⟨qV, eV, EV, ηV, ιV, iV, gV, hiV, sqV⟩ :=
    exists_chartLeg_stalk ρV hV hU p x e C.aV C.etale_aV C.aU C.etale_aU C.m C.cellUV t ηT
      ξ z hz ιU gU
  obtain ⟨qS, eS, ES, ηS, ιS, iS, gS, hiS, sqS⟩ :=
    exists_chartLeg_stalk v hS hV qV
      ({ K := x.K, point := x.point.vcomp ρV } : GeometricPoint V) eV
      C.aS C.etale_aS C.aV C.etale_aV C.p C.cellV (t ≫ C.m) ηV ξ (C.m z)
      (by rw [← hz, Scheme.Hom.comp_apply]) ιV gV
  let IS : (qS.sheafFiber (A := CommRingCat.{u + 1})).obj
        (structureSheafCommRing S.toSchPseudofunctor) ≅
      (p.sheafFiber (A := CommRingCat.{u + 1})).obj
        ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism ρX hX hU).geometric).obj
          ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism f hS hX).geometric).obj
            (structureSheafCommRing S.toSchPseudofunctor))) := ES.app (structureSheafCommRing S.toSchPseudofunctor) ≪≫
    EV.app ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism v hS hV).geometric).obj
      (structureSheafCommRing S.toSchPseudofunctor)) ≪≫
    (p.sheafFiber (A := CommRingCat.{u + 1})).mapIso δ.symm
  let IX : (qX.sheafFiber (A := CommRingCat.{u + 1})).obj
        (structureSheafCommRing X.toSchPseudofunctor) ≅
      (p.sheafFiber (A := CommRingCat.{u + 1})).obj
        ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism ρX hX hU).geometric).obj
          (structureSheafCommRing X.toSchPseudofunctor)) := EX.app (structureSheafCommRing X.toSchPseudofunctor)
  let IV : (qV.sheafFiber (A := CommRingCat.{u + 1})).obj
        (structureSheafCommRing V.toSchPseudofunctor) ≅
      (p.sheafFiber (A := CommRingCat.{u + 1})).obj
        ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism ρV hV hU).geometric).obj
          (structureSheafCommRing V.toSchPseudofunctor)) := EV.app (structureSheafCommRing V.toSchPseudofunctor)
  refine weaklyEtale_tensor_of_chart_cube C.comm C.etale_lift z _ _ ?_ hinj
    (IS.commRingCatIsoToRingEquiv.symm.trans iS) (IX.commRingCatIsoToRingEquiv.symm.trans iX)
    (IV.commRingCatIsoToRingEquiv.symm.trans iV)
    ((Iso.refl _).commRingCatIsoToRingEquiv.symm.trans iU)
    (IS.hom.hom.comp ιS) (IX.hom.hom.comp ιX) (IV.hom.hom.comp ιV)
    ((Iso.refl ((p.sheafFiber (A := CommRingCat.{u + 1})).obj
      (structureSheafCommRing U.toSchPseudofunctor))).hom.hom.comp ιU)
    (weaklyEtale_germ_of_iso IS iS ιS hiS) (weaklyEtale_germ_of_iso IX iX ιX hiX)
    (weaklyEtale_germ_of_iso IV iV ιV hiV) (weaklyEtale_germ_of_iso (Iso.refl _) iU ιU hiU)
    ?_ sqX sqV φ hφX hφV
  · let P := p.sheafFiber (A := CommRingCat.{u + 1})
    exact congrArg CommRingCat.Hom.hom
      ((P.map_comp _ _).symm.trans ((congrArg (fun h => P.map h) hδ).trans (P.map_comp _ _)))
  · have h := stalk_naturality_with_iso EV
      (inducedEtaleRingedToposMorphism v hS hV).structureMap δ
      (ES.hom.app (structureSheafCommRing S.toSchPseudofunctor))
    refine RingHom.ext fun a => ?_
    refine (congrArg (fun h => h.hom (ιS a)) h).trans ?_
    exact congrArg (EV.hom.app (structureSheafCommRing V.toSchPseudofunctor)).hom
      (RingHom.congr_fun sqS a)

end HodgeAtoms.Stack
