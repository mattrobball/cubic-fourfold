module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.sheaf_hom_glue_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.sheaf_hom_glue_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.sheaf_hom_glue_compatible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.sheaf_hom_glue_existsunique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.sheaf_hom_glue_natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.sheaf_hom_glue_comp_pi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.sheaf_hom_glue_fst

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
universe u v

/-- Morphisms into a sheaf over `T` glue from compatible morphisms over the members of a
covering family of `T`. -/
theorem sheafHomGlue {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    {F X : SchemePresheaf.{u}} (hX : Presheaf.IsSheaf Scheme.fppfTopology X)
    (πF : F ⟶ yoneda.obj T) (πX : X ⟶ yoneda.obj T)
    (θ : ∀ i, pullback πF (yoneda.map (f i)) ⟶ X)
    (hθ : ∀ i, θ i ≫ πX = pullback.snd πF (yoneda.map (f i)) ≫ yoneda.map (f i))
    (hcompat : ∀ (V : Scheme.{u}) (q : V ⟶ T) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
        (hg : g ≫ f i = q) (hh : h ≫ f k = q),
      pullback.lift (pullback.fst πF (yoneda.map q)) (pullback.snd πF (yoneda.map q) ≫ yoneda.map g)
        (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg]) ≫ θ i =
      pullback.lift (pullback.fst πF (yoneda.map q)) (pullback.snd πF (yoneda.map q) ≫ yoneda.map h)
        (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hh]) ≫ θ k) :
    ∃! θ₀ : F ⟶ X, θ₀ ≫ πX = πF ∧
      ∀ i, pullback.fst πF (yoneda.map (f i)) ≫ θ₀ = θ i := by
  have hmem : ∀ (W : Scheme.{u}) (x : F.obj (op W)),
      Sieve.ofArrows (fun i => pullback (πF.app (op W) x) (f i))
        (fun i => pullback.fst (πF.app (op W) x) (f i)) ∈ Scheme.fppfTopology W :=
    fun W x => sheafHomGlue_mem_cover f hcover πF W x
  have hsec : ∀ (W : Scheme.{u}) (x : F.obj (op W)) (i : ι),
      ∃ s : (pullback πF (yoneda.map (f i))).obj (op (pullback (πF.app (op W) x) (f i))),
        (pullback.fst πF (yoneda.map (f i))).app _ s =
          F.map (pullback.fst (πF.app (op W) x) (f i)).op x ∧
        (pullback.snd πF (yoneda.map (f i))).app _ s =
          pullback.snd (πF.app (op W) x) (f i) :=
    fun W x i => sheafHomGlue_sectionExists πF (f i) x
      (pullback.fst (πF.app (op W) x) (f i)) (pullback.snd (πF.app (op W) x) (f i))
      pullback.condition
  choose sec hsecfst hsecsnd using hsec
  have hcompat' := sheafHomGlue_compatible f πF θ hcompat sec hsecfst hsecsnd
  have hsh := sheafHomGlue_existsUnique f hX πF θ sec hmem hcompat'
  choose θ₀ hθ₀ using fun W x => (hsh W x).exists
  have hnat : ∀ {W W' : Scheme.{u}} (g : W ⟶ W') (x : F.obj (op W')),
      θ₀ W (F.map g.op x) = X.map g.op (θ₀ W' x) :=
    sheafHomGlue_natural f πF θ sec hsecfst hsecsnd hsh θ₀ hθ₀
  let θ₀NatTrans : F ⟶ X :=
    { app := fun W => TypeCat.ofHom (θ₀ W.unop)
      naturality := by
        intro Y Z φ
        ext x
        exact hnat φ.unop x }
  refine ⟨θ₀NatTrans, ⟨?_, ?_⟩, ?_⟩
  · ext ⟨W⟩ x
    show πX.app (op W) (θ₀ W x) = πF.app (op W) x
    exact sheafHomGlue_comp_pi_apply f πF πX θ hθ sec hsecsnd hmem θ₀ hθ₀ W x
  · intro i
    ext ⟨W⟩ s
    show θ₀ W ((pullback.fst πF (yoneda.map (f i))).app (op W) s) = (θ i).app (op W) s
    exact sheafHomGlue_fst_apply f πF θ hcompat sec hsecfst hsecsnd hsh θ₀ hθ₀ i W s
  · intro θ' hθ'
    ext ⟨W⟩ x
    show θ'.app (op W) x = θ₀ W x
    apply (hsh W x).unique
    · intro i
      calc X.map (pullback.fst (πF.app (op W) x) (f i)).op (θ'.app (op W) x)
        = θ'.app _ (F.map (pullback.fst (πF.app (op W) x) (f i)).op x) :=
            (NatTrans.naturality_apply θ' _ _).symm
        _ = θ'.app _ ((pullback.fst πF (yoneda.map (f i))).app _ (sec W x i)) := by
            rw [hsecfst]
        _ = (θ i).app _ (sec W x i) := by
            have hh := congrFun (congrArg (fun φ : pullback πF (yoneda.map (f i)) ⟶ X =>
              ⇑(ConcreteCategory.hom (φ.app (op (pullback (πF.app (op W) x) (f i)))))) (hθ'.2 i))
              (sec W x i)
            simpa only [NatTrans.comp_app, CategoryTheory.hom_comp, comp_apply] using hh
    · exact hθ₀ W x

end HodgeAtoms
