module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.iff.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_family
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_vertical
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.comparison_composition_geometric_cells.equivariant_total

/-! # Postcomposition with a map of targets is unique -/

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
set_option quotPrecheck false in
local notation "Fam(" p "," m ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p m)

/-- Two functors to families of marked maps are isomorphic if their curves are naturally isomorphic,
with the marks and the maps. -/
theorem qrrFamilyFunctorIso {K : Type*} [Category* K] {S X : Scheme.{0}} {sY : X ⟶ S} {n : ℕ}
    (R R' : K ⥤ Fam(sY,n))
    (c : ∀ z, (R.obj z).fiber.of.obj.curve.total ≅ (R'.obj z).fiber.of.obj.curve.total)
    (b : ∀ z, (R.obj z).base ≅ (R'.obj z).base)
    (hb : ∀ z, (c z).hom ≫ (R'.obj z).fiber.of.obj.curve.toBase =
      (R.obj z).fiber.of.obj.curve.toBase ≫ (b z).hom.left)
    (hm : ∀ z i, (R.obj z).fiber.of.obj.curve.marking i ≫ (c z).hom =
      (b z).hom.left ≫ (R'.obj z).fiber.of.obj.curve.marking i)
    (hf : ∀ z, (c z).hom ≫ (R'.obj z).fiber.of.obj.map ≫ pullback.fst sY (R'.obj z).base.hom =
      (R.obj z).fiber.of.obj.map ≫ pullback.fst sY (R.obj z).base.hom)
    (nb : ∀ z w (f : z ⟶ w), (b z).hom ≫ (R'.map f).base = (R.map f).base ≫ (b w).hom)
    (nc : ∀ z w (f : z ⟶ w), (c z).hom ≫ markedMapCurveMap (R'.map f) =
      markedMapCurveMap (R.map f) ≫ (c w).hom) : Nonempty (R ≅ R') := by
  have hl (z) : (b z).hom.left ≫ (b z).inv.left = 𝟙 _ := by
    rw [← Over.comp_left, Iso.hom_inv_id, Over.id_left]
  have hr (z) : (b z).inv.left ≫ (b z).hom.left = 𝟙 _ := by
    rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left]
  have hi (z) : IsIso (b z).hom.left := ⟨_, hl z, hr z⟩
  have hi' (z) : IsIso (b z).inv.left := ⟨_, hr z, hl z⟩
  have hb' (z) : (c z).inv ≫ (R.obj z).fiber.of.obj.curve.toBase =
      (R'.obj z).fiber.of.obj.curve.toBase ≫ (b z).inv.left := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hb z, Category.assoc, hl z, Category.comp_id]
  have hm' (z) (i) : (R'.obj z).fiber.of.obj.curve.marking i ≫ (c z).inv =
      (b z).inv.left ≫ (R.obj z).fiber.of.obj.curve.marking i := by
    rw [Iso.comp_inv_eq, Category.assoc, hm z i, ← Category.assoc, hr z, Category.id_comp]
  have hf' (z) : (c z).inv ≫ (R.obj z).fiber.of.obj.map ≫ pullback.fst sY (R.obj z).base.hom =
      (R'.obj z).fiber.of.obj.map ≫ pullback.fst sY (R'.obj z).base.hom := by
    rw [Iso.inv_comp_eq, hf z]
  choose u hu hu' using fun z => markedMapCurveMap_exists (b z).hom (c z).hom
    (IsPullback.of_horiz_isIso ⟨hb z⟩) (hm z) (hf z)
  choose v hv hv' using fun z => markedMapCurveMap_exists (b z).inv (c z).inv
    (IsPullback.of_horiz_isIso ⟨hb' z⟩) (hm' z) (hf' z)
  have uv (z) : u z ≫ v z = 𝟙 _ := markedMapCurveMap_ext
    ((congrArg₂ (· ≫ ·) (hu z) (hv z)).trans (b z).hom_inv_id)
    (by rw [markedMapCurveMap_comp, hu', hv', Iso.hom_inv_id, markedMapCurveMap_id])
  have vu (z) : v z ≫ u z = 𝟙 _ := markedMapCurveMap_ext
    ((congrArg₂ (· ≫ ·) (hv z) (hu z)).trans (b z).inv_hom_id)
    (by rw [markedMapCurveMap_comp, hu', hv', Iso.inv_hom_id, markedMapCurveMap_id])
  refine ⟨NatIso.ofComponents (fun z => ⟨u z, v z, uv z, vu z⟩) fun {z w} f => ?_⟩
  refine markedMapCurveMap_ext ?_ ?_
  · exact (congrArg ((R.map f).base ≫ ·) (hu w)).trans ((nb z w f).symm.trans
      (congrArg (· ≫ (R'.map f).base) (hu z)).symm)
  · rw [markedMapCurveMap_comp, markedMapCurveMap_comp, hu', hu', nc]

/-- Two functors to families of marked maps to `X` whose curves are those of the same families of
marked maps to `Y`, composed with a map `t : Y ⟶ X`, are isomorphic. -/
theorem qrrFamilyFunctorIso_of_postcomp {K : Type*} [Category* K] {S X Y : Scheme.{0}} {sX : X ⟶ S}
    {sY : Y ⟶ S} {n : ℕ} (t : Y ⟶ X) (L : K ⥤ Fam(sY,n)) (R R' : K ⥤ Fam(sX,n))
    (c : ∀ z, (L.obj z).fiber.of.obj.curve.total ≅ (R.obj z).fiber.of.obj.curve.total)
    (c' : ∀ z, (L.obj z).fiber.of.obj.curve.total ≅ (R'.obj z).fiber.of.obj.curve.total)
    (b : ∀ z, (L.obj z).base ≅ (R.obj z).base) (b' : ∀ z, (L.obj z).base ≅ (R'.obj z).base)
    (hb : ∀ z, (c z).hom ≫ (R.obj z).fiber.of.obj.curve.toBase =
      (L.obj z).fiber.of.obj.curve.toBase ≫ (b z).hom.left)
    (hb' : ∀ z, (c' z).hom ≫ (R'.obj z).fiber.of.obj.curve.toBase =
      (L.obj z).fiber.of.obj.curve.toBase ≫ (b' z).hom.left)
    (hm : ∀ z i, (L.obj z).fiber.of.obj.curve.marking i ≫ (c z).hom =
      (b z).hom.left ≫ (R.obj z).fiber.of.obj.curve.marking i)
    (hm' : ∀ z i, (L.obj z).fiber.of.obj.curve.marking i ≫ (c' z).hom =
      (b' z).hom.left ≫ (R'.obj z).fiber.of.obj.curve.marking i)
    (hf : ∀ z, (c z).hom ≫ (R.obj z).fiber.of.obj.map ≫ pullback.fst sX (R.obj z).base.hom =
      (L.obj z).fiber.of.obj.map ≫ pullback.fst sY (L.obj z).base.hom ≫ t)
    (hf' : ∀ z, (c' z).hom ≫ (R'.obj z).fiber.of.obj.map ≫ pullback.fst sX (R'.obj z).base.hom =
      (L.obj z).fiber.of.obj.map ≫ pullback.fst sY (L.obj z).base.hom ≫ t)
    (nb : ∀ z w (f : z ⟶ w), (b z).hom ≫ (R.map f).base = (L.map f).base ≫ (b w).hom)
    (nb' : ∀ z w (f : z ⟶ w), (b' z).hom ≫ (R'.map f).base = (L.map f).base ≫ (b' w).hom)
    (nc : ∀ z w (f : z ⟶ w), (c z).hom ≫ markedMapCurveMap (R.map f) =
      markedMapCurveMap (L.map f) ≫ (c w).hom)
    (nc' : ∀ z w (f : z ⟶ w), (c' z).hom ≫ markedMapCurveMap (R'.map f) =
      markedMapCurveMap (L.map f) ≫ (c' w).hom) : Nonempty (R ≅ R') := by
  have hr (z) : (b z).inv.left ≫ (b z).hom.left = 𝟙 _ := by
    rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left]
  have hl (z) : (b z).hom.left ≫ (b z).inv.left = 𝟙 _ := by
    rw [← Over.comp_left, Iso.hom_inv_id, Over.id_left]
  refine qrrFamilyFunctorIso R R' (fun z => (c z).symm ≪≫ c' z) (fun z => (b z).symm ≪≫ b' z)
    (fun z => ?_) (fun z i => ?_) (fun z => ?_) (fun z w f => ?_) (fun z w f => ?_)
  · rw [Iso.trans_hom, Iso.symm_hom, Iso.trans_hom, Iso.symm_hom, Over.comp_left, Category.assoc,
      hb' z, Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, hb z, Category.assoc,
      Category.assoc, ← Category.assoc (b z).hom.left, hl z, Category.id_comp]
  · rw [Iso.trans_hom, Iso.symm_hom, Iso.trans_hom, Iso.symm_hom, Over.comp_left, Category.assoc,
      ← hm' z i, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ (c' z).hom) ?_
    rw [Iso.comp_inv_eq, Category.assoc, hm z i, ← Category.assoc, hr z, Category.id_comp]
  · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hf' z, Iso.inv_comp_eq, hf z]
  · rw [Iso.trans_hom, Iso.symm_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, nb' z w f,
      Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, nb z w f, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc]
  · rw [Iso.trans_hom, Iso.symm_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, nc' z w f,
      Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, nc z w f, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc]

private theorem eqToHom_square {T U P Q P' Q' : Scheme.{0}} {u : P ⟶ Q} {v : P' ⟶ Q'} {f f' : T ⟶ U}
    (a : P = T) (b : Q = U) (a' : P' = T) (b' : Q' = U) (h : P = P') (h' : Q = Q')
    (e : eqToHom a.symm ≫ u ≫ eqToHom b = f) (e' : eqToHom a'.symm ≫ v ≫ eqToHom b' = f')
    (hf : f = f' := by rfl) : eqToHom h ≫ v = u ≫ eqToHom h' := by
  subst a b h h' e hf
  simpa using e'

private theorem over_square {S T U : Scheme.{0}} {P Q P' Q' : Over S} (b : P ≅ P') (b' : Q ≅ Q')
    (u : P ⟶ Q) (v : P' ⟶ Q') (a₁ : P.left = T) (a₂ : Q.left = U) (a₁' : P'.left = T)
    (a₂' : Q'.left = U) (h : ∃ h, b.hom.left = eqToHom h) (h' : ∃ h, b'.hom.left = eqToHom h)
    {f : T ⟶ U} (e : eqToHom a₁.symm ≫ u.left ≫ eqToHom a₂ = f)
    (e' : eqToHom a₁'.symm ≫ v.left ≫ eqToHom a₂' = f) : b.hom ≫ v = u ≫ b'.hom := by
  obtain ⟨h₁, e₁⟩ := h
  obtain ⟨h₂, e₂⟩ := h'
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, Over.comp_left, e₁, e₂]
  exact eqToHom_square a₁ a₂ a₁' a₂' h₁ h₂ e e'

private theorem family_base_square {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    {z w : Pseudofunctor.CoGrothendieck M(Y,n,β).X.toSchPseudofunctor} (f : z ⟶ w) :
    eqToHom (stableMapFamily_base z).symm ≫ ((stableMapFamily Y n β).map f).base.left ≫
      eqToHom (stableMapFamily_base w) = f.base := by
  have := degreeStableMapProperty_isClosed Y n β
  exact sliceExtensionTotalComparison_map_base_left
    (degreeStableMapProperty Y n β).fullsubcategory f

private theorem comp_base_square {P : SchPseudofunctor.{0}} {A : SmoothProjectiveComplexVariety}
    {n : ℕ} {d : H₂(A)} (g : P ⟶ M(A,n,d).X.toSchPseudofunctor) {z w : Pseudofunctor.CoGrothendieck P}
    (f : z ⟶ w) :
    eqToHom (stableMapFamily_base ((Pseudofunctor.CoGrothendieck.map g).obj z)).symm ≫
      ((Pseudofunctor.CoGrothendieck.map g ⋙ stableMapFamily A n d).map f).base.left ≫
      eqToHom (stableMapFamily_base ((Pseudofunctor.CoGrothendieck.map g).obj w)) = f.base :=
  family_base_square ((Pseudofunctor.CoGrothendieck.map g).map f)

/-- The isomorphisms of bases in a postcomposition are natural. -/
theorem qrrFlowGRRPostcomp_base {P : SchPseudofunctor.{0}} {S X X' : Scheme.{0}} {sX : X ⟶ S}
    {sX' : X' ⟶ S} {m : ℕ}
    (L : Pseudofunctor.CoGrothendieck P ⥤ Fam(sX,m)) (R : Pseudofunctor.CoGrothendieck P ⥤ Fam(sX',m))
    (hL : ∀ z, (L.obj z).base.left = z.base) (hR : ∀ z, (R.obj z).base.left = z.base)
    (sL : ∀ {z w} (f : z ⟶ w), eqToHom (hL z).symm ≫ (L.map f).base.left ≫ eqToHom (hL w) = f.base)
    (sR : ∀ {z w} (f : z ⟶ w), eqToHom (hR z).symm ≫ (R.map f).base.left ≫ eqToHom (hR w) = f.base)
    (b : ∀ z, (L.obj z).base ≅ (R.obj z).base) (hb : ∀ z, ∃ h, (b z).hom.left = eqToHom h)
    (z w) (f : z ⟶ w) : (b z).hom ≫ (R.map f).base = (L.map f).base ≫ (b w).hom :=
  over_square (b z) (b w) (L.map f).base (R.map f).base (hL z) (hL w) (hR z) (hR w) (hb z) (hb w)
    (sL f) (sR f)

set_option quotPrecheck false in
local notation "GG(" g "," A "," n "," β ")" => Pseudofunctor.CoGrothendieck.map g ⋙ stableMapFamily A n β

/-- Two maps to a stack of stable maps are isomorphic if the curves of the families which they give
are those of the same families of marked maps to `Y`, composed with a map of targets. -/
theorem qrrFamilyMapIso_of_postcomp {P : SchPseudofunctor.{0}} {A : SmoothProjectiveComplexVariety}
    {n : ℕ} {d : H₂(A)} {Y : Scheme.{0}} {sY : Y ⟶ Spec (CommRingCat.of ℂ)} (t : Y ⟶ A.scheme)
    (g g' : P ⟶ M(A,n,d).X.toSchPseudofunctor) (L : Pseudofunctor.CoGrothendieck P ⥤ Fam(sY,n))
    (hL : ∀ z, (L.obj z).base.left = z.base)
    (sL : ∀ {z w} (f : z ⟶ w), eqToHom (hL z).symm ≫ (L.map f).base.left ≫ eqToHom (hL w) = f.base)
    (c : ∀ z, (L.obj z).fiber.of.obj.curve.total ≅ (GG(g,A,n,d).obj z).fiber.of.obj.curve.total)
    (c' : ∀ z, (L.obj z).fiber.of.obj.curve.total ≅ (GG(g',A,n,d).obj z).fiber.of.obj.curve.total)
    (b : ∀ z, (L.obj z).base ≅ (GG(g,A,n,d).obj z).base)
    (b' : ∀ z, (L.obj z).base ≅ (GG(g',A,n,d).obj z).base)
    (h₁ : ∀ z, ∃ h, (b z).hom.left = eqToHom h) (h₁' : ∀ z, ∃ h, (b' z).hom.left = eqToHom h)
    (hb : ∀ z, (c z).hom ≫ (GG(g,A,n,d).obj z).fiber.of.obj.curve.toBase =
      (L.obj z).fiber.of.obj.curve.toBase ≫ (b z).hom.left)
    (hb' : ∀ z, (c' z).hom ≫ (GG(g',A,n,d).obj z).fiber.of.obj.curve.toBase =
      (L.obj z).fiber.of.obj.curve.toBase ≫ (b' z).hom.left)
    (hm : ∀ z i, (L.obj z).fiber.of.obj.curve.marking i ≫ (c z).hom =
      (b z).hom.left ≫ (GG(g,A,n,d).obj z).fiber.of.obj.curve.marking i)
    (hm' : ∀ z i, (L.obj z).fiber.of.obj.curve.marking i ≫ (c' z).hom =
      (b' z).hom.left ≫ (GG(g',A,n,d).obj z).fiber.of.obj.curve.marking i)
    (hf : ∀ z, (c z).hom ≫ (GG(g,A,n,d).obj z).fiber.of.obj.map ≫
        pullback.fst A.structureMap (GG(g,A,n,d).obj z).base.hom =
      (L.obj z).fiber.of.obj.map ≫ pullback.fst sY (L.obj z).base.hom ≫ t)
    (hf' : ∀ z, (c' z).hom ≫ (GG(g',A,n,d).obj z).fiber.of.obj.map ≫
        pullback.fst A.structureMap (GG(g',A,n,d).obj z).base.hom =
      (L.obj z).fiber.of.obj.map ≫ pullback.fst sY (L.obj z).base.hom ≫ t)
    (nc : ∀ z w (f : z ⟶ w), (c z).hom ≫ markedMapCurveMap (GG(g,A,n,d).map f) =
      markedMapCurveMap (L.map f) ≫ (c w).hom)
    (nc' : ∀ z w (f : z ⟶ w), (c' z).hom ≫ markedMapCurveMap (GG(g',A,n,d).map f) =
      markedMapCurveMap (L.map f) ≫ (c' w).hom) : Nonempty (g ≅ g') := by
  have := (qrrStableMapFamilyFullyFaithful A n d).1
  have := (qrrStableMapFamilyFullyFaithful A n d).2
  obtain ⟨θ⟩ := qrrFamilyFunctorIso_of_postcomp t L (GG(g,A,n,d)) (GG(g',A,n,d)) c c' b b' hb hb'
    hm hm' hf hf'
    (qrrFlowGRRPostcomp_base L (GG(g,A,n,d)) hL
      (fun z => stableMapFamily_base ((Pseudofunctor.CoGrothendieck.map g).obj z)) sL
      (comp_base_square g) b h₁)
    (qrrFlowGRRPostcomp_base L (GG(g',A,n,d)) hL
      (fun z => stableMapFamily_base ((Pseudofunctor.CoGrothendieck.map g').obj z)) sL
      (comp_base_square g') b' h₁') nc nc'
  obtain ⟨σ, -⟩ := exists_strongTransIso_of_total_comp (stableMapFamily A n d) θ
  exact ⟨σ⟩

/-- Two maps of stable-map stacks which are postcomposition with the same map of targets are
isomorphic. -/
theorem qrrFlowGRRPostcomp_unique {Y A : SmoothProjectiveComplexVariety} (j : Y.over ⟶ A.over)
    {n : ℕ} {β : H₂(Y)} {d : H₂(A)} (g g' : StackOver.Hom M(Y,n,β) M(A,n,d))
    (hg : QrrFlowGRRPostcomp j g) (hg' : QrrFlowGRRPostcomp j g') :
    Nonempty ((show M(Y,n,β).X.toSchPseudofunctor ⟶ M(A,n,d).X.toSchPseudofunctor from g.left) ≅
      g'.left) := by
  obtain ⟨c, b, h₁, h₂, h₃, h₄, h₅⟩ := (qrrFlowGRRPostcomp_iff j g).1 hg
  obtain ⟨c', b', h₁', h₂', h₃', h₄', h₅'⟩ := (qrrFlowGRRPostcomp_iff j g').1 hg'
  exact qrrFamilyMapIso_of_postcomp j.left (Over.Hom.left g) (Over.Hom.left g')
    (stableMapFamily Y n β) stableMapFamily_base family_base_square c c' b b' h₁ h₁' h₂ h₂' h₃ h₃'
    h₄ h₄' h₅ h₅'

end HodgeAtoms
