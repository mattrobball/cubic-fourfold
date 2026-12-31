module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fibre_product_atlas_comparison_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.smooth_atlas_of_algebraic_space_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

/-!
# The 2-fibre product of algebraic stacks has a smooth atlas

Step of `def.stack_layer.users.normal_cone.artin_stack` (Stacks Project, Lemma 94.14.2, Tag 04TF):
for smooth atlases `U -> X` and `W -> Z`, a smooth atlas of the algebraic space `U x_Y W` gives,
by composition, a smooth surjective atlas of `X x_Y Z`. The full construction is still outstanding.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If `X`, `Y`, `Z` are algebraic stacks and `f : X ⟶ Y`, `g : Z ⟶ Y` are morphisms of stacks,
the 2-fibre product stack `twoFibreProductStack f g` has a smooth atlas. -/
@[blueprint "def.stack_layer.users.normal_cone.two_fibre_product_smooth_atlas"]
theorem twoFibreProduct_nonempty_smoothAtlas {X Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Z Y)
    (hX : IsAlgebraicStack X) (hY : IsAlgebraicStack Y) (hZ : IsAlgebraicStack Z) :
    Nonempty (SmoothAtlas (twoFibreProductStack f g).toSchPseudofunctor) := by
  obtain ⟨A⟩ := hX.nonempty_smoothAtlas
  obtain ⟨B⟩ := hZ.nonempty_smoothAtlas
  let a : StackInGroupoids.Hom (schemeStack A.U) X := A.map
  let b : StackInGroupoids.Hom (schemeStack B.U) Z := B.map
  obtain ⟨R, -⟩ := (hY.diagonal A.U (a.vcomp f)).2.2 B.U (b.vcomp g)
  obtain ⟨c, -, -, -, hcSm, hcSurj⟩ :=
    twoFibreProduct_atlasComparison_smoothSurj f g a b
      A.isSmooth A.isSurjective B.isSmooth B.isSurjective R
  have hsub : ∀ {d : LocallyDiscrete (Scheme.{u})ᵒᵖ}
      {x y : (Pseudofunctor.ofPresheaf.{u + 1} R.space).obj d} (f g : x ⟶ y), f = g := by
    intro d x y f g
    obtain ⟨⟨T⟩⟩ := d
    exact Subsingleton.elim _ _
  let e : (TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheaf
        ⟨R.space, R.isAlgebraicSpace.isSheaf⟩).toSchPseudofunctor.StrongTrans
      (ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩).toSchPseudofunctor :=
    { app := fun b => Cat.Hom.ofFunctor (𝟭 _)
      naturality := fun {a b} u =>
        Cat.Hom.isoMk (NatIso.ofComponents
          (fun x => Iso.refl _)
          (fun _ => hsub _ _))
      naturality_naturality := fun {a b u v} η => by
        obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
        apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
        exact hsub _ _
      naturality_id := fun b => by
        apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
        exact hsub _ _
      naturality_comp := fun {a b c} u v => by
        apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
        exact hsub _ _ }
  have he : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv e :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mpr fun T => by
      show Functor.IsEquivalence
        ((𝟭 ((TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheaf
          ⟨R.space, R.isAlgebraicSpace.isSheaf⟩).toSchPseudofunctor.obj
            ⟨Opposite.op T⟩)))
      infer_instance
  have hcSm' : IsRepresentableWith (HoldsViaSome @Smooth) (e ≫ c) :=
    IsRepresentableWith.precomp_fiberwiseEquiv e he c hcSm
  have hcSurj' : IsRepresentableWith (HoldsViaSome @Surjective) (e ≫ c) :=
    IsRepresentableWith.precomp_fiberwiseEquiv e he c hcSurj
  exact smoothAtlas_of_algebraicSpace_smoothSurj R.isAlgebraicSpace (e ≫ c) hcSm' hcSurj'

end HodgeAtoms.Stack
