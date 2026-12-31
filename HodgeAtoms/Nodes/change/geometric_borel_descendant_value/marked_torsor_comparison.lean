module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_along
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_fiber_const
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor

/-! # Comparison of the two sections of a mixed torsor -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Limits
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms

@[blueprint "_private.HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_point.0.HodgeAtoms.iso_comp_eqToIso_base_comp"]
theorem iso_comp_eqToIso_base_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (W : C ⥤ D) (F : D ⥤ E) {t : E}
    (κ : (W ⋙ F) ⟶ (Functor.const C).obj t)
    {x y : C} (h : x = y) {z : D} (e : W.obj y ≅ z) {u : F.obj z ⟶ t}
    (he : F.map e.hom ≫ u = κ.app y) :
    F.map (W.mapIso (eqToIso h) ≪≫ e).hom ≫ u = κ.app x := by
  subst h
  simp [he]

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance high] SubMulAction.mulAction
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Comparing the chart torsor map `ρ` with the canonical torsor map on `a.mixed qZ` and pulling
back along the `i`-th and `j`-th evaluation morphisms shows that the two induced sections
`tK i` and `tK j` of the torsor over `wX.base` agree. -/
@[blueprint "_private.HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_point.0.HodgeAtoms.stage_pr_torsor_section_eq"]
theorem stage_pr_torsor_section_eq
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    {n : ℕ} {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (X : FppfSliceStack S)
    (AX : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val) :
    let Z := schemeActionEquivariantChowStack T Y.over (𝟙 T)
    let q := stackActionQuotientForget T X AX
    let qZ := stackActionQuotientForget T Z.stack Z.action
    let PX := stackActionQuotientSlicePresentation T X AX
    let PZ := stackActionQuotientSlicePresentation T Z.stack Z.action
    let cX := Pseudofunctor.CoGrothendieck.map (Over.Hom.left (a.toQuotient q))
    let cM := Pseudofunctor.CoGrothendieck.map (Over.Hom.left (a.toQuotient qZ))
    let WX := cX ⋙ sliceExtensionTotalComparison PX.1 ⋙ PX.2.val.functor
    let WZ := cM ⋙ sliceExtensionTotalComparison PZ.1 ⋙ PZ.2.val.functor
    let R := WZ ⋙ Pseudofunctor.CoGrothendieck.forget _
    let H := quotientSlice (T).X (Over.mk (𝟙 S))
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let Efunc := torsorTotalSpace T ⋙ CategoryTheory.Mod.forget (T).X
    ∀ (α : Fin n → (AX.action ⟶ Z.action.action))
      (bpoint : ComplexPoint a.pair.quotient)
      (u : ComplexPoint a.pair.torsorObject.E)
      (hu_left : u.left ≫ a.pair.torsorObject.π.left = bpoint.left)
      (rep : Z.stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over))
      (ρ : R ⟶ (Functor.const _).obj t)
      (_ : ∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as)
        (ρ.app x))
      (m' : (a.mixed q).X.toSchPseudofunctor.obj ⟨op S⟩)
      (hwXbase : (WX.obj ⟨S, m'⟩).base.base = Over.mk (𝟙 S))
      (i j : Fin n)
      (yZ : Fin n → (a.mixed qZ).X.toSchPseudofunctor.CoGrothendieck)
      (hyZ_base : ∀ k, (yZ k).base = S)
      (hyZ_eq : ∀ k, yZ k =
        (Pseudofunctor.CoGrothendieck.map (stackActionMixedQuotientMapAlong T X AX
          a.classifying Z.stack Z.action (α k)).left).obj ⟨S, m'⟩)
      (_ : ∀ k, (yZ k).fiber.snd.down.as = eqToHom (hyZ_base k) ≫ bpoint.left)
      (sK : ∀ k, Over.mk (𝟙 S) ⟶ Efunc.obj (WZ.obj (yZ k)).base)
      (_ : ∀ k, (show Over.mk (𝟙 S) ⟶ a.pair.torsorObject.E from
        sK k ≫ Efunc.map (ρ.app (yZ k))) = u),
      ∃ (eW : ∀ k, WZ.obj (yZ k) ≅
          (stackActionQuotientTotalMap T (α k)).obj (WX.obj ⟨S, m'⟩)),
        sK i ≫ Efunc.map (eW i).hom.base = sK j ≫ Efunc.map (eW j).hom.base := by
  classical
  intro Z q qZ PX PZ cX cM WX WZ R H t Efunc α bpoint u hu_left rep ρ htotal m' hwXbase
    i j yZ hyZ_base hyZ_eq hzsnd sK hsK_u
  let wX : StackActionQuotientTotal T AX := WX.obj ⟨S, m'⟩
  let wZ (k : Fin n) := WZ.obj (yZ k)
  obtain ⟨g₀, hg₀⟩ :=
    mixed_torsor_map_const_on_proper_integral_fiber Y a bpoint u hu_left rep ρ htotal
  have halong (k : Fin n) :=
    mixedCanonicalTorsorMap_along a X Z.stack AX Z.action (α k) ⟨S, m'⟩
  choose eK heK using halong
  let eW (k : Fin n) : wZ k ≅ (stackActionQuotientTotalMap T (α k)).obj wX :=
    WZ.mapIso (eqToIso (hyZ_eq k)) ≪≫ eK k
  refine ⟨eW, ?_⟩
  have heW_base (k : Fin n) :
      (eW k).hom.base ≫ (mixedCanonicalTorsorMap a X AX).app ⟨S, m'⟩ =
        (mixedCanonicalTorsorMap a Z.stack Z.action).app (yZ k) :=
    iso_comp_eqToIso_base_comp WZ (Pseudofunctor.CoGrothendieck.forget _)
      (mixedCanonicalTorsorMap a Z.stack Z.action) (hyZ_eq k) (eK k) (heK k)
  let tK (k : Fin n) : Over.mk (𝟙 S) ⟶ wX.base.fiber.E :=
    sK k ≫ Efunc.map (eW k).hom.base
  let _ : ModObj (T).X a.pair.torsorObject.E := a.pair.torsorObject.act
  let _ : IsFppfGTorsor (G := (T).X) a.pair.torsorObject.π := a.pair.torsorObject.isTorsor
  let _ : Group (Over.mk (𝟙 S) ⟶ (T).X) := CategoryTheory.Hom.group
  let _ : MulAction (Over.mk (𝟙 S) ⟶ (T).X) (Over.mk (𝟙 S) ⟶ a.pair.torsorObject.E) :=
    CategoryTheory.Hom.mulAction (Over.mk (𝟙 S))
  let κX : wX.base.fiber.E ⟶ a.pair.torsorObject.E :=
    Efunc.map ((mixedCanonicalTorsorMap a X AX).app ⟨S, m'⟩)
  have htK_u (k : Fin n) : g₀ • (tK k ≫ κX) = u := by
    have h1 : tK k ≫ κX =
        (show Over.mk (𝟙 S) ⟶ a.pair.torsorObject.E from
          sK k ≫ Efunc.map ((mixedCanonicalTorsorMap a Z.stack Z.action).app (yZ k))) :=
      (Category.assoc _ _ _).trans (congrArg (sK k ≫ ·)
        ((Efunc.map_comp (eW k).hom.base _).symm.trans (congrArg Efunc.map (heW_base k))))
    have hconst := hg₀ (yZ k) (hyZ_base k) (hzsnd k) (sK k)
    exact (congrArg (g₀ • ·) h1).trans (hconst.symm.trans (hsK_u k))
  have htij_κ : tK i ≫ κX = tK j ≫ κX := by
    have h := (htK_u i).trans (htK_u j).symm
    have hinv := congrArg (g₀⁻¹ • ·) h
    simpa [inv_smul_smul] using hinv
  let _ : ModObj (T).X wX.base.fiber.E := wX.base.fiber.act
  let _ : MulAction (Over.mk (𝟙 S) ⟶ (T).X) (Over.mk (𝟙 S) ⟶ wX.base.fiber.E) :=
    CategoryTheory.Hom.mulAction (Over.mk (𝟙 S))
  let _ : IsFppfGTorsor (G := (T).X) wX.base.fiber.π := wX.base.fiber.isTorsor
  have htij_proj : tK i ≫ wX.base.fiber.π = tK j ≫ wX.base.fiber.π := by
    have h1 : (tK i ≫ wX.base.fiber.π) ≫ eqToHom hwXbase = 𝟙 (Over.mk (𝟙 S)) :=
      Over.mkIdTerminal.hom_ext _ _
    have h2 : (tK j ≫ wX.base.fiber.π) ≫ eqToHom hwXbase = 𝟙 (Over.mk (𝟙 S)) :=
      Over.mkIdTerminal.hom_ext _ _
    exact (cancel_mono (eqToHom hwXbase)).mp (h1.trans h2.symm)
  obtain ⟨hdiff, hhdiff, -⟩ :=
    IsFppfGTorsor.existsUnique_smul_eq (G := (T).X) wX.base.fiber.π (tK i) (tK j) htij_proj
  have : IsModHom (T).X κX :=
    ((torsorTotalSpace T).map ((mixedCanonicalTorsorMap a X AX).app ⟨S, m'⟩)).isModHom
  have hhdiff_one : hdiff = 1 := by
    have hsm : hdiff • (tK i ≫ κX) = tK i ≫ κX := by
      rw [← IsModHom.map_smul (M := (T).X) κX hdiff (tK i), hhdiff, htij_κ]
    obtain ⟨_, _, huniq⟩ :=
      IsFppfGTorsor.existsUnique_smul_eq (G := (T).X) a.pair.torsorObject.π
        (tK i ≫ κX) (tK i ≫ κX) rfl
    exact (huniq hdiff hsm).trans (huniq 1 (one_smul _ _)).symm
  exact (one_smul _ (tK i)).symm.trans ((congrArg (· • tK i) hhdiff_one.symm).trans hhdiff)

end HodgeAtoms
