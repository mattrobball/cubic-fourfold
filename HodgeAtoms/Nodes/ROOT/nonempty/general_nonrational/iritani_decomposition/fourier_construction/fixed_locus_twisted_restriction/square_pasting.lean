module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.section_laws
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Pasting the two upper squares with a common section carries their
chain-rule relation to the pullback along a fixed map. -/
theorem bigJFixed_square_pasting
    {Z X W P F Y : StackInGroupoids.{0}}
    (hZ : IsDeligneMumford Z) (hX : IsDeligneMumford X)
    (hW : IsDeligneMumford W) (hP : IsDeligneMumford P)
    (hF : IsDeligneMumford F) (hY : IsDeligneMumford Y)
    (inc : StackInGroupoids.Hom Z X) (h : StackInGroupoids.Hom W P)
    (q : StackInGroupoids.Hom W Z)
    (p a : StackInGroupoids.Hom P X)
    (u : StackInGroupoids.Hom F W) (σ : StackInGroupoids.Hom Y P)
    (i : StackInGroupoids.Hom F Y) (g : StackInGroupoids.Hom Y Y)
    (c : Cell(W, X; q.vcomp inc, h.vcomp p))
    (ac : Cell(W, X; q.vcomp inc, h.vcomp a))
    (b : Cell(F, P; u.vcomp h, i.vcomp σ))
    (η : Cell(Y, X; σ.vcomp a, g.vcomp (σ.vcomp p)))
    (ha : i = i.vcomp g)
    (hsub : ∀ l r : StackInGroupoids.Hom F X, Subsingleton (Cell(F, X; l, r)))
    {Ω : DifferentialStackModules X} {N : DifferentialStackModules P}
    {V : DifferentialStackModules Y}
    (d : (dmModulePullback p hX hP).obj Ω ≅ N)
    (e : (dmModulePullback a hX hP).obj Ω ≅ N)
    (t : (dmModulePullback σ hP hY).obj N ≅ V)
    (D : (dmModulePullback g hY hY).obj V ≅ V)
    (hc : (dmModulePullbackComp σ a hY hP hX).inv.app Ω ≫
      (dmModulePullback σ hP hY).map e.hom ≫ t.hom =
    (etalePullbackTwoIso hX hY η).hom.app Ω ≫
      (dmModulePullbackComp g (σ.vcomp p) hY hY hX).inv.app Ω ≫
      (dmModulePullback g hY hY).map
        ((dmModulePullbackComp σ p hY hP hX).inv.app Ω ≫
          (dmModulePullback σ hP hY).map d.hom ≫ t.hom) ≫ D.hom) :
    let R := dmModulePullback u hW hF
    let C := dmModulePullback i hY hF
    let φ : C.obj V ⟶ C.obj V :=
      (dmModulePullbackCongr hY hF ha).hom.app V ≫
      (dmModulePullbackComp i g hF hY hY).inv.app V ≫ C.map D.hom
    let L := squarePullbackMap hZ hX hW hP inc p q h c d.hom
    let J := squarePullbackMap hZ hX hW hP inc a q h ac e.hom
    let B := squarePullbackMap hW hP hF hY h σ u i b t.hom
    R.map J ≫ B = (R.map L ≫ B) ≫ φ := by
  intro R C φ L J B
  have transport (k : StackInGroupoids.Hom F Z) (f : StackInGroupoids.Hom Y X)
      (j : StackInGroupoids.Hom F Y) (hj : j = i.vcomp g)
      (l : Cell(F, X; k.vcomp inc, i.vcomp (g.vcomp f)))
      (r : Cell(F, X; k.vcomp inc, j.vcomp f))
      (δ : (dmModulePullback f hX hY).obj Ω ⟶ V) :
      squarePullbackMap hZ hX hF hY inc (g.vcomp f) k i l
        ((dmModulePullbackComp g f hY hY hX).inv.app Ω ≫
          (dmModulePullback g hY hY).map δ ≫ D.hom) =
        squarePullbackMap hZ hX hF hY inc f k j r δ ≫
        (dmModulePullbackCongr hY hF hj).hom.app V ≫
        (dmModulePullbackComp i g hF hY hY).inv.app V ≫ C.map D.hom := by
    subst j
    have hl : l = r ≪≫ Pseudofunctor.StrongTrans.associator i g f :=
      (hsub _ _).elim _ _
    rw [hl, dmModulePullbackCongr_hom_app, eqToHom_refl, Category.id_comp,
      squarePullbackMap_def, squarePullbackMap_def, etalePullbackTwoIso_trans,
      Iso.trans_hom, NatTrans.comp_app]
    have hn := (dmModulePullbackComp i g hF hY hY).inv.naturality δ
    have he := dmModulePullbackComp_inv_associator hX hY hY hF f g i Ω
    dsimp only [C]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← Category.assoc ((dmModulePullback (i.vcomp g) hY hF).map δ), hn, Category.assoc,
      ← Category.assoc ((dmModulePullbackComp (i.vcomp g) f hF hY hX).inv.app Ω), he]
    simp only [Category.assoc, CategoryTheory.Functor.comp_map]
  apply (cancel_epi ((dmModulePullbackComp u q hF hW hZ).inv.app
    ((dmModulePullback inc hX hZ).obj Ω))).mp
  dsimp only [R, L, J, B, φ]
  rw [squarePullbackMap_paste, ← Category.assoc _ (_ ≫ _),
    squarePullbackMap_paste, hc, squarePullbackMap_whiskerLeft]
  exact transport (u.vcomp q) (σ.vcomp p) i ha _ _ _

end HodgeAtoms
